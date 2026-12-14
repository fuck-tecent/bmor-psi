import Mathlib
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle003
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle005
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle007
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle008

section
section







open Finset
namespace SmoothPred.V2.Primitive.Grid

abbrev Root := Σ _u : ℕ, Σ _c : ℕ, ℤ × ℤ

structure Cell (q : ℕ) where
  N : ℕ
  W : ℕ
  a : ℕ
  b : ℕ
  A : ℕ
  B : ℕ
  C : ℤ
  D : ℤ
  α : ℝ
  β : ℝ
  x : ZMod q
  y : ZMod q
  hp : PrimitiveMod W a b
  hW : 0 < W
  hAB : A ≤ B
  hN : B ≤ N
  hpos : 0 < N
  ha : 0 ≤ α
  hab : α ≤ β
  hb : β ≤ 1
  hCD : C ≤ D
  hdiv : q ∣ W
  hdet : (a:ZMod q)*y-(b:ZMod q)*x=1

namespace Cell
variable {q : ℕ} [NeZero q] (K : Cell q)

noncomputable def roots : Finset Root :=
  (Ioc K.A K.B).sigma fun u =>
    ((Ioc ⌊K.α*u⌋₊ ⌊K.β*u⌋₊).filter fun c =>
      u ≡ K.a [MOD K.W] ∧ c ≡ K.b [MOD K.W] ∧ u.Coprime c).sigma fun c =>
        prescribed K.C K.D K.x K.y u c

theorem mem_roots (u c : ℕ) (v d : ℤ) :
    (⟨u,c,v,d⟩ : Root) ∈ K.roots ↔
      (K.A < u ∧ u ≤ K.B) ∧
      ((K.α < (c:ℝ)/u ∧ (c:ℝ)/u ≤ K.β) ∧
        u ≡ K.a [MOD K.W] ∧ c ≡ K.b [MOD K.W] ∧ u.Coprime c) ∧
      K.C < v ∧ v ≤ K.D ∧ (u:ℤ)*d-(c:ℤ)*v=1 ∧ (v:ZMod q)=K.x ∧ (d:ZMod q)=K.y := by
  simp only [roots,mem_sigma,mem_filter,mem_Ioc]
  apply and_congr_right
  intro hu
  have hu' : 0 < u := (Nat.zero_le _).trans_lt hu.1
  have huR : (0:ℝ) < u := by exact_mod_cast hu'
  rw [Nat.floor_lt (mul_nonneg K.ha huR.le), Nat.le_floor_iff (mul_nonneg (K.ha.trans K.hab) huR.le),
      lt_div_iff₀ huR,div_le_iff₀ huR]
  apply and_congr_right
  intro hc
  exact mem_prescribed hu' hc.2.2.2 K.hdiv hc.2.1 hc.2.2.1 K.hdet

omit [NeZero q] in
noncomputable def mass : ℝ := ((K.B:ℝ)-K.A)*rowMain K.W K.α K.β K.C K.D q

omit [NeZero q] in
noncomputable def err : ℝ := prefixBudget K.N K.W K.A K.C K.D q

theorem count_error : |(K.roots.card:ℝ)-K.mass| ≤ K.err := by
  have h := root_prefix_error K.hp K.hW K.hAB K.hN K.hpos K.ha K.hab K.hb K.hCD K.x K.y
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub K.hAB] at h
  simpa only [roots,card_sigma,Nat.cast_sum,sum_filter,Nat.cast_ite,Nat.cast_zero,rootsAt,mass,err]
    using h



theorem signed_error (F : Root → ℂ) (z : ℂ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ w ∈ K.roots, ‖F w-z‖ ≤ δ) :
    ‖(∑ w ∈ K.roots, F w)-z*(K.mass:ℂ)‖ ≤
      ‖z‖*K.err+(K.mass+K.err)*δ := by
  have he := K.count_error
  have hm : (K.roots.card:ℝ) ≤ K.mass + K.err := by linarith [le_abs_self ((K.roots.card:ℝ)-K.mass)]
  have h₁ : ‖z*((K.roots.card:ℂ)-(K.mass:ℂ))‖ ≤ ‖z‖*K.err := by
    rw [norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  have h₂ : ‖∑ w ∈ K.roots, (F w-z)‖ ≤ (K.mass+K.err)*δ := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hm hd
  apply le_trans _ ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact le_of_eq (congrArg (fun t : ℂ => ‖t‖) (by ring))

end Cell




theorem signed_grid {ι : Type*} {q : ℕ} [NeZero q] (s : Finset ι) (K : ι → Cell q)
    (w z : ι → ℂ) (F : ι → Root → ℂ) (δ : ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ δ i) (h : ∀ i ∈ s, ∀ r ∈ (K i).roots, ‖F i r-z i‖ ≤ δ i) :
    ‖(∑ i ∈ s, w i * ∑ r ∈ (K i).roots, F i r) -
      (∑ i ∈ s, w i * (z i*((K i).mass:ℂ)))‖ ≤
    ∑ i ∈ s, ‖w i‖ * (‖z i‖*(K i).err + ((K i).mass+(K i).err)*δ i) := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left ((K i).signed_error (F i) (z i) (hd i hi) (h i hi)) (norm_nonneg _)

noncomputable def wave (x : ℝ) : ℂ := Complex.exp (Complex.I*x)

theorem wave_diff (x y : ℝ) : ‖wave x-wave y‖ ≤ |x-y| := by
  have he : wave x-wave y = (wave (x-y)-1)*wave y := by
    rw [sub_mul,one_mul,wave,wave,wave,← Complex.exp_add,Complex.ofReal_sub]
    ring_nf
  rw [he,norm_mul,show ‖wave y‖ = 1 from Complex.norm_exp_I_mul_ofReal y,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le


noncomputable def rad (x y h k : ℝ) : ℝ := h*(|y|+k)+|x| *k

theorem drift_mul {x y a b h k : ℝ} (hx : |x-a| ≤ h) (hy : |y-b| ≤ k) :
    |x*y-a*b| ≤ rad a b h k := by
  have h₀ : |y| ≤ |b|+k := by
    have he := (abs_add_le b (y-b)).trans (add_le_add le_rfl hy)
    rwa [add_sub_cancel] at he
  rw [show x*y-a*b = (x-a)*y+a*(y-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx h₀ (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

structure Point where
  s : ℝ
  t : ℝ
  ρ : ℝ

structure Term where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  m : ℝ
  n : ℝ

namespace Term
variable (T : Term) (P H : Point)



noncomputable def eval : ℝ :=
  T.m*(P.s*P.t*((T.a+P.ρ*T.b)*(T.c+P.ρ*T.d)))+T.n*(T.a+P.ρ*T.b)

noncomputable def radius : ℝ :=
  |T.m| *rad (P.s*P.t) ((T.a+P.ρ*T.b)*(T.c+P.ρ*T.d))
    (rad P.s P.t H.s H.t)
    (rad (T.a+P.ρ*T.b) (T.c+P.ρ*T.d) (H.ρ*|T.b|) (H.ρ*|T.d|)) +
    |T.n| *(H.ρ*|T.b|)

theorem drift (Q : Point) (hs : |Q.s-P.s| ≤ H.s)
    (ht : |Q.t-P.t| ≤ H.t) (hr : |Q.ρ-P.ρ| ≤ H.ρ) :
    |T.eval Q-T.eval P| ≤ T.radius P H := by
  have hl (a b : ℝ) : |(a+Q.ρ*b)-(a+P.ρ*b)| ≤ H.ρ*|b| := by
    rw [show (a+Q.ρ*b)-(a+P.ρ*b)=(Q.ρ-P.ρ)*b by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have hxy := drift_mul (drift_mul hs ht) (drift_mul (hl T.a T.b) (hl T.c T.d))
  unfold eval radius
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hxy (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hl _ _) (abs_nonneg _))

theorem xy (a b c d s t ρ U V m : ℝ) (hs : s ≠ 0) :
    m*((s*(a+ρ*b))*(t*(c+ρ*d)+d/(U*V*s))) =
    (Term.mk a b c d m (m*d/(U*V))).eval ⟨s,t,ρ⟩ := by
  simp only [eval,div_eq_mul_inv,mul_inv_rev]
  linear_combination (m*(a+ρ*b)*d*V⁻¹*U⁻¹) * (mul_inv_cancel₀ hs)

end Term

theorem path_drift {ι : Type*} (s : Finset ι) (T : ι → Term) (θ : ℝ) (P H Q : Point)
    (hs : |Q.s-P.s| ≤ H.s) (ht : |Q.t-P.t| ≤ H.t) (hr : |Q.ρ-P.ρ| ≤ H.ρ) :
    ‖wave (θ+∑ i ∈ s, (T i).eval Q)-wave (θ+∑ i ∈ s, (T i).eval P)‖ ≤
      ∑ i ∈ s, (T i).radius P H := by
  apply (wave_diff _ _).trans
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (T i).drift P H Q hs ht hr)

noncomputable def point (U V : ℝ) (w : Root) : Point :=
  ⟨(w.1:ℝ)/U,(w.2.2.1:ℝ)/V,(w.2.1:ℝ)/w.1⟩

namespace Cell
variable {q : ℕ} [NeZero q] (K : Cell q)

noncomputable def corner (U V : ℝ) : Point := ⟨K.A/U,K.C/V,K.α⟩

noncomputable def span (U V : ℝ) : Point :=
  ⟨((K.B:ℝ)-K.A)/U,((K.D:ℝ)-K.C)/V,K.β-K.α⟩

theorem coords {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (w : Root) (hw : w ∈ K.roots) :
    |(point U V w).s-(K.corner U V).s| ≤ (K.span U V).s ∧
    |(point U V w).t-(K.corner U V).t| ≤ (K.span U V).t ∧
    |(point U V w).ρ-(K.corner U V).ρ| ≤ (K.span U V).ρ := by
  rcases w with ⟨u,c,v,d⟩
  obtain ⟨⟨hua,hub⟩,⟨⟨hca,hcb⟩,_⟩,hvc,hvd,_⟩ := (K.mem_roots u c v d).mp hw
  simp only [point,corner,span]
  refine ⟨?_,?_,?_⟩
  · rw [← sub_div,abs_div,abs_of_pos hU,abs_of_nonneg (sub_nonneg.mpr
      (by exact_mod_cast hua.le : (K.A:ℝ) ≤ u))]
    exact div_le_div_of_nonneg_right (sub_le_sub (by exact_mod_cast hub) le_rfl) hU.le
  · rw [← sub_div,abs_div,abs_of_pos hV,abs_of_nonneg (sub_nonneg.mpr
      (by exact_mod_cast hvc.le : (K.C:ℝ) ≤ v))]
    exact div_le_div_of_nonneg_right (sub_le_sub (by exact_mod_cast hvd) le_rfl) hV.le
  · rw [abs_of_nonneg (sub_nonneg.mpr hca.le)]
    exact sub_le_sub hcb le_rfl




theorem path_error {ι : Type*} (s : Finset ι) (T : ι → Term) (θ : ℝ)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    ‖(∑ w ∈ K.roots, wave (θ+∑ i ∈ s, (T i).eval (point U V w))) -
      wave (θ+∑ i ∈ s, (T i).eval (K.corner U V))*(K.mass:ℂ)‖ ≤
      K.err + (K.mass+K.err)*|∑ i ∈ s, (T i).radius (K.corner U V) (K.span U V)| := by
  have h := K.signed_error (fun w => wave (θ+∑ i ∈ s, (T i).eval (point U V w)))
    (wave (θ+∑ i ∈ s, (T i).eval (K.corner U V)))
    (abs_nonneg (∑ i ∈ s, (T i).radius (K.corner U V) (K.span U V))) (by
      intro w hw
      obtain ⟨hs,ht,hr⟩ := K.coords hU hV w hw
      exact (path_drift s T θ _ _ _ hs ht hr).trans (le_abs_self _))
  simpa only [wave,Complex.norm_exp_I_mul_ofReal,one_mul] using h

end Cell
end SmoothPred.V2.Primitive.Grid
end


section






open Finset
namespace SmoothPred.V2.Primitive.Grid.Boundary

structure Surface where
  x₀ : ℝ
  y₀ : ℝ
  z₀ : ℝ
  a : ℝ
  b : ℝ
  g : ℝ → ℝ
  c : ℝ
  ξ : ℝ
  R : ℝ
  L : ℝ
  hξ : 0 < ξ
  hR : 0 ≤ R
  hL : 0 ≤ L
  lip : ∀ y y' : ℝ, 1 ≤ y → 1 ≤ y' → |g y-g y'| ≤ L*|y-y'|

def strip (x₀ h : ℝ) (i : ℕ) (x : ℝ) : Prop :=
  x₀+i*h ≤ x ∧ x ≤ x₀+i*h+h

namespace Surface
variable (T : Surface)

def Hit (h : ℝ) (j k i : ℕ) : Prop :=
  ∃ x y z : ℝ, strip T.x₀ h i x ∧ strip T.y₀ h j y ∧ strip T.z₀ h k z ∧
    |x| ≤ T.R ∧ 1 ≤ y ∧ T.ξ ≤ T.a+T.b*z ∧ x*(T.a+T.b*z)+T.g y=T.c

noncomputable def cost : ℝ := 2+(T.R*|T.b|+T.L)/T.ξ

theorem cost_nonneg : 0 ≤ T.cost := by
  unfold cost
  have := T.hR
  have := T.hL
  have := T.hξ
  positivity

theorem separation {h : ℝ} (hh : 0 < h) {j k i i' : ℕ}
    (hi : T.Hit h j k i) (hi' : T.Hit h j k i') :
    (i':ℝ)-i+1 ≤ T.cost := by
  obtain ⟨x,y,z,⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩,_,hy1,hτ,he⟩ := hi
  obtain ⟨X,Y,Z,⟨hX,hX'⟩,⟨hY,hY'⟩,⟨hZ,hZ'⟩,hXR,hY1,_,he'⟩ := hi'
  have hd : |T.g y-T.g Y| ≤ T.L*h :=
    (T.lip y Y hy1 hY1).trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith,by linarith⟩) T.hL)
  have hz₀ : |z-Z| ≤ h := abs_le.mpr ⟨by linarith,by linarith⟩
  have hd' : |X*T.b*(z-Z)| ≤ T.R*|T.b| *h := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hXR (abs_nonneg _)) hz₀
      (abs_nonneg _) (mul_nonneg T.hR (abs_nonneg _))
  have eq : (X-x)*(T.a+T.b*z) = X*T.b*(z-Z)+(T.g y-T.g Y) := by
    linear_combination he' - he
  have hw : |X-x| * T.ξ ≤ (T.R*|T.b|+T.L)*h := by
    apply (mul_le_mul_of_nonneg_left hτ (abs_nonneg (X-x))).trans
    rw [← abs_of_pos (T.hξ.trans_le hτ),← abs_mul,eq,add_mul]
    exact (abs_add_le _ _).trans (add_le_add hd' hd)
  have heq : |X-x| ≤ (T.R*|T.b|+T.L)/T.ξ*h := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ T.hξ).mpr hw
  unfold cost
  apply (mul_le_mul_iff_left₀ hh).mp
  linarith [le_abs_self (X-x)]

noncomputable def fibre (h : ℝ) (n j k : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (T.Hit h j k)

theorem fibre_card {h : ℝ} (hh : 0 < h) (n j k : ℕ) :
    ((T.fibre h n j k).card:ℝ) ≤ T.cost := by
  classical
  let f := T.fibre h n j k
  by_cases hf : f.Nonempty
  · have hm := f.min'_mem hf
    have hM := f.max'_mem hf
    have hle := f.min'_le _ hM
    have hs : f ⊆ Icc (f.min' hf) (f.max' hf) := fun i hi =>
      mem_Icc.mpr ⟨f.min'_le i hi,f.le_max' i hi⟩
    have hd := T.separation hh (j:=j) (k:=k) (i:=f.min' hf) (i':=f.max' hf)
      (mem_filter.mp hm).2 (mem_filter.mp hM).2
    have hc : (f.card:ℝ) ≤ ((Icc (f.min' hf) (f.max' hf)).card:ℝ) := by
      exact_mod_cast card_le_card hs
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hc
    change (f.card:ℝ) ≤ _
    linarith
  · change (f.card:ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hf,card_empty,Nat.cast_zero]
    exact T.cost_nonneg

abbrev Index := ℕ × ℕ × ℕ

noncomputable def boxes (h : ℝ) (n m l : ℕ) (orient : Index → Index) : Finset Index :=
  ((range m) ×ˢ (range l)).biUnion fun jk =>
    (T.fibre h n jk.1 jk.2).image (fun i => orient (i,jk.1,jk.2))

theorem boxes_card {h : ℝ} (hh : 0 < h) (n m l : ℕ) (orient : Index → Index) :
    ((T.boxes h n m l orient).card:ℝ) ≤ (m:ℝ)*l*T.cost := by
  unfold boxes
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _jk ∈ (range m) ×ˢ (range l), T.cost := by
      apply sum_le_sum
      intro jk _
      exact (Nat.cast_le.mpr card_image_le).trans (T.fibre_card hh n jk.1 jk.2)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_product,card_range,card_range,Nat.cast_mul]

end Surface

theorem reciprocal_lip (d : ℝ) (y z : ℝ) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    |d/y-d/z| ≤ |d| * |y-z| := by
  have hy' : 0 < y := by linarith
  have hz' : 0 < z := by linarith
  have h : 1 ≤ y*z := one_le_mul_of_one_le_of_one_le hy hz
  rw [show d/y-d/z=d*(z-y)/(y*z) by field_simp,abs_div,abs_mul,abs_sub_comm z y,
      abs_of_pos (mul_pos hy' hz')]
  exact div_le_self (by positivity) h



noncomputable def standard (x₀ y₀ z₀ a b c d ξ R : ℝ) (hξ : 0 < ξ) (hR : 0 ≤ R) : Surface where
  x₀ := x₀
  y₀ := y₀
  z₀ := z₀
  a := a
  b := b
  c := c
  g y := d/y
  ξ := ξ
  R := R
  L := |d|
  hξ := hξ
  hR := hR
  hL := abs_nonneg d
  lip := reciprocal_lip d

structure Face where
  surf : Surface
  orient : Surface.Index → Surface.Index
  n : ℕ
  m : ℕ
  l : ℕ

noncomputable def bad {ι : Type*} (s : Finset ι) (T : ι → Face) (h : ℝ) : Finset Surface.Index :=
  s.biUnion fun i =>
    (T i).surf.boxes h (T i).n (T i).m (T i).l (T i).orient

theorem bad_volume {ι : Type*} (s : Finset ι) (T : ι → Face) {h : ℝ} (hh : 0 < h) :
    ((bad s T h).card:ℝ)*h^3 ≤
      h*∑ i ∈ s, (((T i).m:ℝ)*h)*(((T i).l:ℝ)*h)*(T i).surf.cost := by
  unfold bad
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity))
  rw [Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_right ((T i).surf.boxes_card hh _ _ _ _) (by positivity : 0 ≤ h^3)).trans
    (le_of_eq (by ring))



theorem charge {ι : Type*} {s : Finset ι} {T : ι → Face} {h : ℝ} {i : ι}
    (hi : i ∈ s) {j k r : ℕ} (hj : j < (T i).m) (hk : k < (T i).l) (hr : r < (T i).n)
    (hw : (T i).surf.Hit h j k r) : (T i).orient (r,j,k) ∈ bad s T h := by
  classical
  exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨(j,k),
    mem_product.mpr ⟨mem_range.mpr hj,mem_range.mpr hk⟩,
    mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr hr,hw⟩,rfl⟩⟩⟩




theorem bad_signed {ι : Type*} {q : ℕ} [NeZero q]
    (s : Finset ι) (T : ι → Face) {h : ℝ} (hh : 0 < h)
    (K : Surface.Index → Cell q) (F : Surface.Index → Root → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ i ∈ bad s T h, (K i).mass ≤ M*h^3)
    (hf : ∀ i ∈ bad s T h, ∀ w ∈ (K i).roots, ‖F i w‖ ≤ 1) :
    ‖∑ i ∈ bad s T h, ∑ w ∈ (K i).roots, F i w‖ ≤
      M*(h*∑ i ∈ s, (((T i).m:ℝ)*h)*(((T i).l:ℝ)*h)*(T i).surf.cost) +
        ∑ i ∈ bad s T h, (K i).err := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ bad s T h, (M*h^3+(K i).err) := by
      apply sum_le_sum
      intro i hi
      have he := (K i).signed_error (F i) 0 zero_le_one
        (fun w hw => by simpa using hf i hi w hw)
      simp only [zero_mul,sub_zero,norm_zero,zero_add,mul_one] at he
      exact he.trans (add_le_add (hm i hi) le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_left_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left (bad_volume s T hh) hM) le_rfl



theorem cell_cap {q : ℕ} (K : Cell q) {h U V : ℝ} (hh : 0 ≤ h) (hV : 0 ≤ V)
    (hs : (K.B:ℝ)-K.A ≤ U*h) (ht : (K.D:ℝ)-K.C ≤ V*h) (hr : K.β-K.α ≤ h) :
    K.mass ≤ (U*V*|eulerDensity K.W|/q)*h^3 := by
  have hs' : 0 ≤ (K.B:ℝ)-K.A := sub_nonneg.mpr (by exact_mod_cast K.hAB)
  have ht' : 0 ≤ (K.D:ℝ)-K.C := sub_nonneg.mpr (by exact_mod_cast K.hCD)
  have hr' := sub_nonneg.mpr K.hab
  unfold Cell.mass rowMain lengthQ
  calc
    _ ≤ (U*h)*(V*h/q*((h:ℝ)*|eulerDensity K.W|)) := by
      apply mul_le_mul_of_nonneg_left _ hs' |>.trans
        (mul_le_mul_of_nonneg_right hs (by positivity))
      apply mul_le_mul_of_nonneg_left _ (div_nonneg ht' (Nat.cast_nonneg _)) |>.trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)) (by positivity))
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hr').trans
        (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
    _ = _ := by ring

end SmoothPred.V2.Primitive.Grid.Boundary
end


section







open Finset MeasureTheory
namespace SmoothPred.V2.Primitive.Grid

variable {X : Type*} [MeasurableSpace X] {q : ℕ} [NeZero q]
    {μ : Measure X} {F : X → ℂ}

theorem Cell.integral_error (K : Cell q) {S : Set X} (hs : μ S < ⊤)
    (hi : IntegrableOn F S μ) (G : Root → ℂ) (z : ℂ)
    {δ ε : ℝ} (hd : 0 ≤ δ) (hg : ∀ w ∈ K.roots, ‖G w-z‖ ≤ δ)
    (hf : ∀ x ∈ S, ‖F x-z‖ ≤ ε) :
    ‖(∑ w ∈ K.roots, G w) - ∫ x in S, F x ∂μ‖ ≤
      ‖z‖*K.err+(K.mass+K.err)*δ + ‖z‖*|K.mass-μ.real S| + ε*μ.real S := by
  have h₁ := K.signed_error G z hd hg
  have h₂ : ‖z*((K.mass:ℂ)-(μ.real S:ℂ))‖ ≤ ‖z‖*|K.mass-μ.real S| := by
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h₃ := norm_setIntegral_le_of_norm_le_const (f:=fun x => F x-z) hs hf
  rw [integral_sub hi (integrableOn_const (C:=z) hs.ne),setIntegral_const,Complex.real_smul] at h₃
  have h₄ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  apply le_trans _ ((norm_sub_le _ _).trans (add_le_add h₄ h₃))
  exact le_of_eq (congrArg (fun t : ℂ => ‖t‖) (by ring))

theorem grid_integral {ι : Type*} (s : Finset ι) (K : ι → Cell q) (S : ι → Set X)
    (hs : ∀ i ∈ s, MeasurableSet (S i)) (hdj : (s : Set ι).Pairwise (Function.onFun Disjoint S))
    (hμ : ∀ i ∈ s, μ (S i) < ⊤) (hi : ∀ i ∈ s, IntegrableOn F (S i) μ)
    (G : ι → Root → ℂ) (z : ι → ℂ) (δ ε : ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ δ i)
    (hg : ∀ i ∈ s, ∀ w ∈ (K i).roots, ‖G i w-z i‖ ≤ δ i)
    (hf : ∀ i ∈ s, ∀ x ∈ S i, ‖F x-z i‖ ≤ ε i) :
    ‖(∑ i ∈ s, ∑ w ∈ (K i).roots, G i w) - ∫ x in ⋃ i ∈ s, S i, F x ∂μ‖ ≤
      ∑ i ∈ s, (‖z i‖*(K i).err+((K i).mass+(K i).err)*δ i +
        ‖z i‖*|(K i).mass-μ.real (S i)| + ε i*μ.real (S i)) := by
  rw [integral_biUnion_finset s hs hdj hi,← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i h =>
    (K i).integral_error (hμ i h) (hi i h) (G i) (z i) (hd i h) (hg i h) (hf i h))

end SmoothPred.V2.Primitive.Grid
end

end


section
open scoped BigOperators Matrix

noncomputable section

namespace SmoothPred.L5Transition

open Finset


def paperJ (L : ℝ) : ℕ := ⌊L ^ (1 / 100 : ℝ)⌋₊


def paperM (L : ℝ) : ℕ := paperJ L + 1


def paperR (L : ℝ) : ℕ := ⌈Real.sqrt L / 2⌉₊


def paperN (L : ℝ) : ℕ := 2 * paperR L

theorem paperJ_lt_M (L : ℝ) : paperJ L < paperM L := by
  simp [paperM]

theorem paperM_pos (L : ℝ) : 0 < paperM L := by
  simp [paperM]




structure V1Scale where
  L : ℝ
  theta : ℝ
  delta : ℝ
  E : ℝ
  C : ℝ
  A : ℝ
  theta_pos : 0 < theta
  theta_le_one : theta ≤ 1
  delta_pos : 0 < delta
  E_nonneg : 0 ≤ E
  C_nonneg : 0 ≤ C
  L_nonneg : 0 ≤ L

namespace V1Scale

def J (s : V1Scale) : ℕ := paperJ s.L
def M (s : V1Scale) : ℕ := paperM s.L
def R (s : V1Scale) : ℕ := paperR s.L
def N (s : V1Scale) : ℕ := paperN s.L

theorem J_lt_M (s : V1Scale) : s.J < s.M := paperJ_lt_M s.L
theorem M_pos (s : V1Scale) : 0 < s.M := paperM_pos s.L




theorem paperMark_eq (s : V1Scale) (h : s.theta = 1) :
    D5.marks s.theta s.L = s.J := by
  simp [D5.marks, V1Scale.J, paperJ, h]


theorem paperPathLength_eq (s : V1Scale) (h : s.theta = 1) :
    D6.d6PathLength s.theta s.L = s.N := by
  simp [D6.d6PathLength, V1Scale.N, paperN, paperR, Real.sqrt_eq_rpow, h]

end V1Scale





structure V1Family (K P : ℕ) (theta L H U V : ℝ) where
  family : Finset (D5.Actual K P theta L H)
  roots : D5.Actual K P theta L H → D5.RootBox
  rootValid : ∀ i ∈ family, (roots i).Valid i U V

namespace V1Family

def physicalSum {K P : ℕ} {theta L H U V : ℝ}
    (F : V1Family K P theta L H U V)
    (v : Fin K → ℝ) (d alpha : ℝ) (xi : ℕ → ℂ) : ℂ :=
  ∑ i ∈ F.family, (F.roots i).physical i v d alpha xi




theorem physicalSum_eq_rootSum {K P : ℕ} {theta L H U V : ℝ}
    (F : V1Family K P theta L H U V)
    (v : Fin K → ℝ) (d alpha : ℝ) (xi : ℕ → ℂ)
    (B : Fin K → Set ℕ)
    (hB : ∀ i k x, x ∈ B i → x ∈ B k → i = k)
    (hc : ∀ i ∈ F.family, ∀ j, (D5.codeOp i j).Valid B) :
    F.physicalSum v d alpha xi =
      ∑ i ∈ F.family,
        D5.pathWeight K (D5.marks theta L + 1)
          (D6.d6PathLength theta L) v d (D5.sharedValues i)
          (D5.labelPhase xi i) * (F.roots i).val i alpha := by
  unfold physicalSum
  apply sum_congr rfl
  intro i hi
  exact D5.physical_root_sum (F.roots i) i v d alpha xi hB (hc i hi)

end V1Family



abbrev V2Root := V2.Primitive.Grid.Root


abbrev V2RealPoint := V2.Primitive.Grid.Point

def rootU (w : V2Root) : ℕ := w.1
def rootC (w : V2Root) : ℕ := w.2.1
def rootV (w : V2Root) : ℤ := w.2.2.1
def rootD (w : V2Root) : ℤ := w.2.2.2



def physicalRootPoint (w : V2Root) : D5.Point :=
  (rootU w, rootC w)



def v2RealPoint (U V : ℝ) (w : V2Root) : V2RealPoint :=
  V2.Primitive.Grid.point U V w

theorem v2RealPoint_apply (U V : ℝ) (w : V2Root) :
    (v2RealPoint U V w).s = (rootU w : ℝ) / U := by
  rcases w with ⟨u, c, v, d⟩
  rfl

theorem v2RealPoint_second (U V : ℝ) (w : V2Root) :
    (v2RealPoint U V w).t = (rootV w : ℝ) / V := by
  rcases w with ⟨u, c, v, d⟩
  rfl

theorem v2RealPoint_ratio (U V : ℝ) (w : V2Root) :
    (v2RealPoint U V w).ρ = (rootC w : ℝ) / (rootU w : ℝ) := by
  rcases w with ⟨u, c, v, d⟩
  rfl



theorem v2Root_coordinate_box {q : ℕ} [NeZero q]
    (K : V2.Primitive.Grid.Cell q) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (w : V2Root) (hw : w ∈ K.roots) :
    |(v2RealPoint U V w).s - (K.corner U V).s| ≤ (K.span U V).s ∧
    |(v2RealPoint U V w).t - (K.corner U V).t| ≤ (K.span U V).t ∧
    |(v2RealPoint U V w).ρ - (K.corner U V).ρ| ≤ (K.span U V).ρ :=
  K.coords hU hV w hw


def realRootMatrix (U V s t rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    if i = 0 then
      if j = 0 then U * s else U * s * rho
    else
      if j = 0 then V * t else V * t * rho + (U * s)⁻¹

theorem realRootMatrix_det (U V s t rho : ℝ) (hUs : U * s ≠ 0) :
    (realRootMatrix U V s t rho).det = 1 := by
  rw [Matrix.det_fin_two]
  change U*s*(V*t*rho + (U*s)⁻¹) - U*s*rho*(V*t) = 1
  calc
    _ = (U*s)*(U*s)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ hUs


def modularRootMatrix (q : ℕ) (w : V2Root) : Matrix (Fin 2) (Fin 2) (ZMod q) :=
  fun i j =>
    if i = 0 then
      if j = 0 then (rootU w : ZMod q) else (rootC w : ZMod q)
    else
      if j = 0 then (rootV w : ZMod q) else (rootD w : ZMod q)

theorem modularRootMatrix_det (q : ℕ) (w : V2Root)
    (h : (rootU w : ZMod q) * (rootD w : ZMod q) -
      (rootC w : ZMod q) * (rootV w : ZMod q) = 1) :
    (modularRootMatrix q w).det = 1 := by
  rw [Matrix.det_fin_two]
  simpa [modularRootMatrix] using h

theorem scaledRootU_ne_zero {U : ℝ} (hU : U ≠ 0) (w : V2Root)
    (hu : rootU w ≠ 0) :
    U * ((rootU w : ℝ) / U) ≠ 0 := by
  rw [mul_div_cancel₀ _ hU]
  exact_mod_cast hu




structure V2Model (q : ℕ) where
  U : ℝ
  V : ℝ
  s : ℝ
  t : ℝ
  rho : ℝ
  realDet : (realRootMatrix U V s t rho).det = 1
  modular : Matrix (Fin 2) (Fin 2) (ZMod q)
  modularDet : modular.det = 1

def V2Model.ofRoot (q : ℕ) (U V : ℝ) (w : V2Root)
    (hU : U ≠ 0) (hu : rootU w ≠ 0)
    (hmod : (rootU w : ZMod q) * (rootD w : ZMod q) -
      (rootC w : ZMod q) * (rootV w : ZMod q) = 1) :
    V2Model q :=
  { U := U
    V := V
    s := (rootU w : ℝ) / U
    t := (rootV w : ℝ) / V
    rho := (rootC w : ℝ) / (rootU w : ℝ)
    realDet := realRootMatrix_det U V _ _ _
      (scaledRootU_ne_zero hU w hu)
    modular := modularRootMatrix q w
    modularDet := modularRootMatrix_det q w hmod }



theorem lineProjection_synthesis (n : ℕ) (hn : 0 < n) (i j : Fin n) :
    (∑ ell, V3.centeredProjector n i ell *
      star (V3.centeredProjector n j ell)) =
      V3.centeredProjector n i j :=
  V3.synthesis_centered_sum n hn i j



theorem slotRegister_mask_expansion {P : Type*} [Fintype P] [DecidableEq P]
    (n : P → ℕ)
    (held : Finset P) (fixed : V5.LineArray n) :
    (∑ E ∈ (univ : Finset P).powerset,
      V5.tensorMatrix (V5.maskFactor n held fixed E)) =
    V5.tensorMatrix (fun p =>
      if p ∈ held then V5.fixedCoordinate (fixed p) else 1) :=
  V5.tensor_mask_expansion n held fixed




theorem rank_zero_endpoint {P : Type*} [Fintype P] [DecidableEq P]
    (n : P → ℕ) (hn : ∀ p, 0 < n p)
    (held E : Finset P) (fixed : V5.LineArray n)
    (hE : E.Nonempty) (x : V5.LineArray n) :
    (∑ a : V5.LineArray n,
      V5.tensorMatrix (V5.maskFactor n held fixed E) x a *
      V5.tensorVector (V5.endpointFactor n held fixed) a) = 0 :=
  V5.endpoint_nonconstant_mask_zero n hn held E fixed hE x


theorem distinct_slotRegister_masks_orthogonal {P : Type*} [Fintype P] [DecidableEq P]
    (n : P → ℕ) (hn : ∀ p, 0 < n p) (held E F : Finset P)
    (fixed : V5.LineArray n) (hne : E ≠ F) :
    V5.tensorMatrix (V5.maskFactor n held fixed E) *
      V5.tensorMatrix (V5.maskFactor n held fixed F) = 0 :=
  V5.tensor_distinct_masks_orthogonal n hn held E F fixed hne



theorem slotRegister_rank_transition {P : Type*} [Fintype P] [DecidableEq P]
    (n : P → ℕ) (hn : ∀ p, 0 < n p)
    (rowHeld colHeld rowE colE : Finset P)
    (rowFixed colFixed : V5.LineArray n)
    (hrow : Disjoint rowHeld rowE) (K : ℕ)
    (hK : (colHeld \ rowHeld).card ≤ K)
    (h : V5.tensorMatrix (V5.maskFactor n rowHeld rowFixed rowE) *
      V5.tensorMatrix (V5.maskFactor n colHeld colFixed colE) ≠ 0) :
    rowE.card ≤ colE.card + K :=
  V5.mask_transition_rank_bound n hn rowHeld colHeld rowE colE
    rowFixed colFixed hrow K hK h



theorem changed_slotRegister_masks_card (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Finset ι × Finset ι) = 4 ^ Fintype.card ι :=
  V4.card_classes ι




theorem nonzero_mask_transition_released {P : Type*}
    [Fintype P] [DecidableEq P]
    (n : P → ℕ) (hn : ∀ p, 0 < n p)
    (rowHeld colHeld rowE colE : Finset P)
    (rowFixed colFixed : V5.LineArray n)
    (hrow : Disjoint rowHeld rowE)
    (h : V5.tensorMatrix (V5.maskFactor n rowHeld rowFixed rowE) *
      V5.tensorMatrix (V5.maskFactor n colHeld colFixed colE) ≠ 0) :
    rowE ⊆ colE ∪ (colHeld \ rowHeld) :=
  V5.mask_transition_released n hn rowHeld colHeld rowE colE
    rowFixed colFixed hrow h

end SmoothPred.L5Transition

end

end


section
open Set MeasureTheory Finset
open scoped ENNReal BigOperators
noncomputable section

namespace SmoothPred.V2.PhaseBV



def first (U s rho : ℝ) (z : ℝ × ℝ) : ℝ :=
  U*s*(z.1+rho*z.2)
def lowerSlope (V rho : ℝ) (z : ℝ × ℝ) : ℝ :=
  V*(z.1+rho*z.2)
def lowerOffset (U s : ℝ) (z : ℝ × ℝ) : ℝ :=
  (U*s)⁻¹*z.2

theorem root_first_row (U V s t rho : ℝ) (z : ℝ × ℝ) :
    (SmoothPred.L5Transition.realRootMatrix U V s t rho) 0 0 * z.1 +
      (SmoothPred.L5Transition.realRootMatrix U V s t rho) 0 1 * z.2 =
    first U s rho z := by
  norm_num [SmoothPred.L5Transition.realRootMatrix, first]
  ; ring

theorem root_lower_row (U V s t rho : ℝ) (z : ℝ × ℝ) :
    (SmoothPred.L5Transition.realRootMatrix U V s t rho) 1 0 * z.1 +
      (SmoothPred.L5Transition.realRootMatrix U V s t rho) 1 1 * z.2 =
    lowerSlope V rho z * t + lowerOffset U s z := by
  norm_num [SmoothPred.L5Transition.realRootMatrix, lowerSlope, lowerOffset]
  ; ring



theorem lowerRow_cut {ι : Type*} {J : Finset ι} (hJ : J.Nonempty)
    (m c lo hi : ι → ℝ) (hm : ∀ j ∈ J, 0 < m j) :
    ∃ a b : ℝ, ∀ t : ℝ,
      (∀ j ∈ J, lo j ≤ m j*t+c j ∧ m j*t+c j ≤ hi j) ↔ t ∈ Icc a b := by
  let L j := (lo j-c j)/m j
  let R j := (hi j-c j)/m j
  refine ⟨J.sup' hJ L, J.inf' hJ R, fun t => ?_⟩
  constructor
  · intro h
    refine ⟨Finset.sup'_le _ _ ?_, Finset.le_inf' _ _ ?_⟩
    · intro j hj
      exact (div_le_iff₀ (hm j hj)).mpr (by linarith [(h j hj).1])
    · intro j hj
      exact (le_div_iff₀ (hm j hj)).mpr (by linarith [(h j hj).2])
  · intro ht j hj
    have ha : L j ≤ t := (Finset.le_sup' L hj).trans ht.1
    have hb : t ≤ R j := ht.2.trans (Finset.inf'_le R hj)
    have ha' := (div_le_iff₀ (hm j hj)).mp ha
    have hb' := (le_div_iff₀ (hm j hj)).mp hb
    exact ⟨by linarith, by linarith⟩

def pathTheta (J : Finset ℕ) (x m c G : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ J, (x j * (m (j+1)*t+c (j+1))/G j -
    x (j+1) * (m j*t+c j)/G (j+1))

def thetaSlope (J : Finset ℕ) (x m G : ℕ → ℝ) : ℝ :=
  ∑ j ∈ J, (x j*m (j+1)/G j - x (j+1)*m j/G (j+1))

def thetaOffset (J : Finset ℕ) (x c G : ℕ → ℝ) : ℝ :=
  ∑ j ∈ J, (x j*c (j+1)/G j - x (j+1)*c j/G (j+1))

theorem pathTheta_affine (J : Finset ℕ) (x m c G : ℕ → ℝ) (t : ℝ) :
    pathTheta J x m c G t = thetaSlope J x m G * t + thetaOffset J x c G := by
  unfold pathTheta thetaSlope thetaOffset
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring



def pathTSlice (K J : Finset ℕ) (ok : Prop) (x m c G : ℕ → ℝ)
    (lo hi p : ℝ) (t : ℝ) : ℂ := by
  classical
  exact if ok ∧ (∀ j ∈ K, lo ≤ m j*t+c j ∧ m j*t+c j ≤ hi)
    then phase 0 (p*pathTheta J x m c G t) t else 0

theorem pathTSlice_BV (K J : Finset ℕ) (hK : K.Nonempty) (ok : Prop)
    (x m c G : ℕ → ℝ) (hm : ∀ j ∈ K, 0 < m j)
    (lo hi p a b : ℝ) (hab : a ≤ b) :
    (∀ t : ℝ, ‖pathTSlice K J ok x m c G lo hi p t‖ ≤ 1) ∧
    eVariationOn (pathTSlice K J ok x m c G lo hi p) (Icc a b) ≤
      ENNReal.ofReal |p*thetaSlope J x m G| * ENNReal.ofReal (b-a) + 2 ∧
    IntervalIntegrable (pathTSlice K J ok x m c G lo hi p) volume a b := by
  classical
  by_cases ho : ok
  · obtain ⟨l,r,hcut⟩ := lowerRow_cut hK m c (fun _ => lo) (fun _ => hi) hm
    have hf : pathTSlice K J ok x m c G lo hi p =
        gatePhase l r (p*thetaSlope J x m G) (p*thetaOffset J x c G) := by
      funext t
      unfold pathTSlice gatePhase
      simp only [ho, true_and, hcut t]
      split
      · have hphase : p*pathTheta J x m c G t =
            p*thetaSlope J x m G*t+p*thetaOffset J x c G := by
          rw [pathTheta_affine]
          ring
        simp [phase, hphase]
      · rfl
    rw [hf]
    exact ⟨gatePhase_norm_le _ _ _ _,
      gatePhase_eVariation _ _ _ _ _ _, (gatePhase_BV_integrable _ _ _ _ _ _ hab).2⟩
  · have hz : pathTSlice K J ok x m c G lo hi p = fun _ => 0 := by
      funext t
      simp [pathTSlice, ho]
    rw [hz]
    have hzero : eVariationOn (fun _ : ℝ => (0 : ℂ)) (Icc a b) = 0 :=
      (eVariationOn.eq_zero_iff _).mpr (by simp)
    simp [hzero]




end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

def quadratic (A B C t : ℝ) := A*t^2+B*t+C

def rhoPhase (A B C t : ℝ) : ℂ := phase 1 0 (quadratic A B C t)

theorem quadratic_diff_bound (A B C : ℝ) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |quadratic A B C x - quadratic A B C y| ≤ (2*|A|+|B|)*|x-y| := by
  rw [show quadratic A B C x - quadratic A B C y =
      (A*(x+y)+B)*(x-y) by unfold quadratic; ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ |A*(x+y)|+|B| := abs_add_le _ _
    _ = |A| * (x+y) + |B| := by rw [abs_mul,abs_of_nonneg (add_nonneg hx.1 hy.1)]
    _ ≤ _ := by
      have hxy : x+y ≤ 2 := by linarith [hx.2,hy.2]
      have hm := mul_le_mul_of_nonneg_left hxy (abs_nonneg A)
      linarith

theorem rhoPhase_edist (A B C : ℝ) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    edist (rhoPhase A B C x) (rhoPhase A B C y) ≤
      ENNReal.ofReal (2*|A|+|B|)*edist x y := by
  have h := (phase_lipschitz 1 0).edist_le_mul (quadratic A B C x) (quadratic A B C y)
  have h' : edist (rhoPhase A B C x) (rhoPhase A B C y) ≤
      edist (quadratic A B C x) (quadratic A B C y) := by
    have hbase : (⟨|(1:ℝ)|,abs_nonneg 1⟩ : NNReal) = 1 := by ext; norm_num
    have hc : ENNReal.ofNNReal (⟨|(1:ℝ)|,abs_nonneg 1⟩ : NNReal) = 1 :=
      (congrArg ENNReal.ofNNReal hbase).trans ENNReal.coe_one
    exact h.trans_eq ((congrArg (fun z : ENNReal => z * edist (quadratic A B C x)
      (quadratic A B C y)) hc).trans (one_mul _))
  refine h'.trans ?_
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (quadratic_diff_bound A B C hx hy)

theorem rhoPhase_eVariation (A B C : ℝ) :
    eVariationOn (rhoPhase A B C) (Icc 0 1) ≤ ENNReal.ofReal (2*|A|+|B|) := by
  apply iSup_le
  rintro ⟨n,⟨u,hu,hs⟩⟩
  let K := ENNReal.ofReal (2*|A|+|B|)
  calc
    _ ≤ ∑ i ∈ Finset.range n, K * edist (u (i+1)) (u i) :=
      Finset.sum_le_sum (fun i _ => rhoPhase_edist A B C (hs _) (hs _))
    _ = K * ENNReal.ofReal (u n-u 0) := by
      rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i+1)-u i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu (by omega)))]
        _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hu (by omega))),
            Finset.sum_range_sub u]
    _ ≤ K * ENNReal.ofReal 1 := by
      apply mul_le_mul' le_rfl
      apply ENNReal.ofReal_le_ofReal
      linarith [(hs n).2,(hs 0).1]
    _ = _ := by simp [K]



theorem gatedRho_integrable {ι : Type*} (S : Finset ι)
    (tests : ι → ℝ → Bool) (gate : ℝ → Bool) (A B C : ℝ)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      (∀ i ∈ S, tests i x = tests i y) → gate x = gate y)
    (hTests : ∀ i ∈ S, eVariationOn (fun t => bitReal (tests i t)) (Icc 0 1) ≠ ∞) :
    eVariationOn (fun t => if gate t then rhoPhase A B C t else 0) (Icc 0 1) ≤
      ENNReal.ofReal (2*|A|+|B|) +
        ∑ i ∈ S, eVariationOn (fun t => bitReal (tests i t)) (Icc 0 1) ∧
    IntervalIntegrable (fun t => if gate t then rhoPhase A B C t else 0) volume 0 1 := by
  have hphase (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : ‖rhoPhase A B C t‖ₑ ≤ 1 := by
    simp [rhoPhase, ← ofReal_norm, phase_norm]
  have hv := gated_enorm_variation S tests gate (rhoPhase A B C) (Icc 0 1) h hphase
  have hb := hv.trans (add_le_add_left (rhoPhase_eVariation A B C) _)
  have hbfin : BoundedVariationOn (fun t => if gate t then rhoPhase A B C t else 0)
      (Icc 0 1) := ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.mpr hTests⟩) hb
  exact ⟨hb,hbfin.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one])⟩



end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

def shearTau (a b r : ℝ) : ℝ := a+r*b

def rootProduct (W s t r a b c d : ℝ) : ℝ :=
  (s*shearTau a b r)*(t*shearTau c d r+d/(W*s))

theorem rootProduct_cancel {W s t r a b c d : ℝ} (hs : s ≠ 0) :
    rootProduct W s t r a b c d =
      s*t*shearTau a b r*shearTau c d r+shearTau a b r*(d/W) := by
  unfold rootProduct
  rw [mul_add]
  congr 1
  · ring
  · rw [div_mul_eq_div_div, mul_comm s, mul_assoc, mul_comm s, div_mul_cancel₀ _ hs]

def pA (s t b d : ℝ) := s*t*b*d
def pB (W s t a b c d : ℝ) := s*t*(a*d+b*c)+b*(d/W)
def pC (W s t a c d : ℝ) := s*t*a*c+a*(d/W)

theorem rootProduct_quadratic {W s t r a b c d : ℝ} (hs : s ≠ 0) :
    rootProduct W s t r a b c d =
      quadratic (pA s t b d) (pB W s t a b c d) (pC W s t a c d) r := by
  rw [rootProduct_cancel hs]
  unfold quadratic pA pB pC shearTau
  ring


theorem rootProduct_s_affine {W s t r a b c d : ℝ} (hs : s ≠ 0) :
    rootProduct W s t r a b c d =
      (t*shearTau a b r*shearTau c d r)*s+shearTau a b r*(d/W) := by
  rw [rootProduct_cancel hs]
  ring


theorem ratio_diff_exact {a b c d x y : ℝ}
    (hdet : a*d-b*c=1)
    (hx : shearTau a b x ≠ 0) (hy : shearTau a b y ≠ 0) :
    shearTau c d y/shearTau a b y - shearTau c d x/shearTau a b x =
      (y-x)/(shearTau a b x*shearTau a b y) := by
  field_simp
  unfold shearTau
  linear_combination (y-x)*hdet

theorem ratio_lipschitz {a b c d x y m : ℝ}
    (hdet : a*d-b*c=1) (hm : 0 < m)
    (hx : m ≤ shearTau a b x) (hy : m ≤ shearTau a b y) :
    |shearTau c d y/shearTau a b y - shearTau c d x/shearTau a b x| ≤
      |y-x|/(m*m) := by
  rw [ratio_diff_exact hdet (ne_of_gt (hm.trans_le hx)) (ne_of_gt (hm.trans_le hy)),
    abs_div, abs_of_pos (mul_pos (hm.trans_le hx) (hm.trans_le hy))]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hm hm)
  exact mul_le_mul hx hy hm.le (hm.trans_le hx).le




end SmoothPred.V2.PhaseBV

namespace SmoothPred.V2.PhaseBV

def rootAngle (J : Finset ℕ) (a b c d wt : ℕ → ℝ) (W p s t r : ℝ) : ℝ :=
  ∑ j ∈ J, p*wt j*rootProduct W s t r (a j) (b j) (c j) (d j)

theorem rootAngle_rho (J : Finset ℕ) (a b c d wt : ℕ → ℝ) (W p s t r : ℝ)
    (hs : s ≠ 0) :
    rootAngle J a b c d wt W p s t r =
      quadratic (∑ j ∈ J, p*wt j*pA s t (b j) (d j))
        (∑ j ∈ J, p*wt j*pB W s t (a j) (b j) (c j) (d j))
        (∑ j ∈ J, p*wt j*pC W s t (a j) (c j) (d j)) r := by
  unfold rootAngle quadratic
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [rootProduct_quadratic hs]
  unfold quadratic
  ring

theorem rootAngle_s (J : Finset ℕ) (a b c d wt : ℕ → ℝ) (W p s t r : ℝ)
    (hs : s ≠ 0) :
    rootAngle J a b c d wt W p s t r =
      (∑ j ∈ J, p*wt j*(t*shearTau (a j) (b j) r*shearTau (c j) (d j) r))*s+
        ∑ j ∈ J, p*wt j*(shearTau (a j) (b j) r*(d j/W)) := by
  unfold rootAngle
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [rootProduct_s_affine hs]
  ring



def signedRootAngle (J : Finset ℕ) (a b G : ℕ → ℝ) (W p s t r : ℝ) : ℝ :=
  rootAngle J a b (fun j => a (j+1)) (fun j => b (j+1)) (fun j => (G j)⁻¹) W p s t r -
  rootAngle J (fun j => a (j+1)) (fun j => b (j+1)) a b (fun j => (G (j+1))⁻¹) W p s t r

theorem signedRootAngle_s_coeff (J : Finset ℕ) (a b G : ℕ → ℝ) (W p t r : ℝ) :
    ∃ A B : ℝ, ∀ s : ℝ, s ≠ 0 →
      signedRootAngle J a b G W p s t r = A*s+B := by
  let A (a b c d wt : ℕ → ℝ) :=
    ∑ j ∈ J, p*wt j*(t*shearTau (a j) (b j) r*shearTau (c j) (d j) r)
  let B (a b d wt : ℕ → ℝ) := ∑ j ∈ J, p*wt j*(shearTau (a j) (b j) r*(d j/W))
  let a' := fun j => a (j+1)
  let b' := fun j => b (j+1)
  let w := fun j => (G j)⁻¹
  let w' := fun j => (G (j+1))⁻¹
  refine ⟨A a b a' b' w-A a' b' a b w', B a b b' w-B a' b' b w', fun s hs => ?_⟩
  unfold signedRootAngle
  rw [rootAngle_s _ _ _ _ _ _ _ _ _ _ _ hs,rootAngle_s _ _ _ _ _ _ _ _ _ _ _ hs]
  dsimp only [A,B,a',b',w,w']
  ring

theorem signedRootAngle_rho_coeff (J : Finset ℕ) (a b G : ℕ → ℝ) (W p s t : ℝ)
    (hs : s ≠ 0) :
    ∃ A B C : ℝ, ∀ r : ℝ,
      signedRootAngle J a b G W p s t r = quadratic A B C r := by
  let A (b d wt : ℕ → ℝ) := ∑ j ∈ J, p*wt j*pA s t (b j) (d j)
  let B (a b c d wt : ℕ → ℝ) := ∑ j ∈ J, p*wt j*pB W s t (a j) (b j) (c j) (d j)
  let C (a c d wt : ℕ → ℝ) := ∑ j ∈ J, p*wt j*pC W s t (a j) (c j) (d j)
  let a' := fun j => a (j+1)
  let b' := fun j => b (j+1)
  let w := fun j => (G j)⁻¹
  let w' := fun j => (G (j+1))⁻¹
  refine ⟨A b b' w-A b' b w', B a b a' b' w-B a' b' a b w',
    C a a' b' w-C a' a b w', fun r => ?_⟩
  unfold signedRootAngle
  rw [rootAngle_rho _ _ _ _ _ _ _ _ _ _ _ hs,rootAngle_rho _ _ _ _ _ _ _ _ _ _ _ hs]
  unfold quadratic
  dsimp only [A,B,C,a',b',w,w']
  ring



end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace SmoothPred.V2.PhaseBV


def fracLine (a b c d t : ℝ) := (a+b*t)/(c+d*t)

theorem fracLine_sub {a b c d x y : ℝ}
    (hx : c+d*x ≠ 0) (hy : c+d*y ≠ 0) :
    fracLine a b c d y - fracLine a b c d x =
      ((b*c-a*d)*(y-x))/((c+d*y)*(c+d*x)) := by
  unfold fracLine
  rw [div_sub_div _ _ hy hx]
  congr 1
  ring

theorem fracLine_monotoneOn {J : Set ℝ} {a b c d : ℝ}
    (hJ : ∀ x ∈ J, 0 < c+d*x) (h : 0 ≤ b*c-a*d) :
    MonotoneOn (fracLine a b c d) J := by
  intro x hx y hy hxy
  apply sub_nonneg.mp
  rw [fracLine_sub (hJ x hx).ne' (hJ y hy).ne']
  exact div_nonneg (mul_nonneg h (sub_nonneg.mpr hxy))
    (mul_nonneg (hJ y hy).le (hJ x hx).le)

theorem fracLine_antitoneOn {J : Set ℝ} {a b c d : ℝ}
    (hJ : ∀ x ∈ J, 0 < c+d*x) (h : b*c-a*d ≤ 0) :
    AntitoneOn (fracLine a b c d) J := by
  intro x hx y hy hxy
  apply sub_nonpos.mp
  rw [fracLine_sub (hJ x hx).ne' (hJ y hy).ne']
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h
      (sub_nonneg.mpr hxy)) (mul_nonneg (hJ y hy).le (hJ x hx).le)

theorem bit_monoOn_variation {test : ℝ → Bool} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn (fun t => bitReal (test t)) (Icc a b)) :
    eVariationOn (fun t => bitReal (test t)) (Icc a b) ≤ 1 := by
  have hmain := hmono.eVariationOn_eq
    (show a ∈ Icc a b from ⟨le_rfl,hab⟩) (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  rw [inter_self] at hmain
  rw [hmain, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  cases ha : test a <;> cases hb : test b <;> norm_num [bitReal,ha,hb]

theorem bit_antiOn_variation {test : ℝ → Bool} {a b : ℝ} (hab : a ≤ b)
    (hanti : AntitoneOn (fun t => bitReal (test t)) (Icc a b)) :
    eVariationOn (fun t => bitReal (test t)) (Icc a b) ≤ 1 := by
  have hmono : MonotoneOn (fun t => -bitReal (test t)) (Icc a b) := by
    intro x hx y hy hxy
    exact neg_le_neg (hanti hx hy hxy)
  have hmain := hmono.eVariationOn_eq
    (show a ∈ Icc a b from ⟨le_rfl,hab⟩) (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  rw [inter_self] at hmain
  have he : eVariationOn (fun t => bitReal (test t)) (Icc a b) =
      eVariationOn (fun t => -bitReal (test t)) (Icc a b) := by
    simp only [eVariationOn, edist_neg_neg]
  rw [he,hmain, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  cases ha : test a <;> cases hb : test b <;> norm_num [bitReal,ha,hb]



theorem monoThreshold_variation {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : MonotoneOn f (Icc a b)) (c : ℝ) :
    eVariationOn (fun t => bitReal (decide (c ≤ f t))) (Icc a b) ≤ 1 ∧
      eVariationOn (fun t => bitReal (decide (f t ≤ c))) (Icc a b) ≤ 1 := by
  constructor
  · apply bit_monoOn_variation hab
    intro x hx y hy hxy
    by_cases hcx : c ≤ f x
    · simp [bitReal, hcx, hcx.trans (hm hx hy hxy)]
    · simp [bitReal,hcx]
      split <;> norm_num
  · apply bit_antiOn_variation hab
    intro x hx y hy hxy
    by_cases hyc : f y ≤ c
    · simp [bitReal,hyc,(hm hx hy hxy).trans hyc]
    · simp [bitReal,hyc]
      split <;> norm_num

theorem antiThreshold_variation {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : AntitoneOn f (Icc a b)) (c : ℝ) :
    eVariationOn (fun t => bitReal (decide (c ≤ f t))) (Icc a b) ≤ 1 ∧
      eVariationOn (fun t => bitReal (decide (f t ≤ c))) (Icc a b) ≤ 1 := by
  constructor
  · apply bit_antiOn_variation hab
    intro x hx y hy hxy
    by_cases hcy : c ≤ f y
    · simp [bitReal,hcy,hcy.trans (hm hx hy hxy)]
    · simp [bitReal,hcy]
      split <;> norm_num
  · apply bit_monoOn_variation hab
    intro x hx y hy hxy
    by_cases hxc : f x ≤ c
    · simp [bitReal,hxc,(hm hx hy hxy).trans hxc]
    · simp [bitReal,hxc]
      split <;> norm_num

theorem fracThreshold_variation {a b A B C D : ℝ} (hab : a ≤ b)
    (hpos : ∀ x ∈ Icc a b, 0 < C+D*x) (k : ℝ) :
    eVariationOn (fun t => bitReal (decide (k ≤ fracLine A B C D t))) (Icc a b) ≤ 1 ∧
      eVariationOn (fun t => bitReal (decide (fracLine A B C D t ≤ k))) (Icc a b) ≤ 1 := by
  rcases le_total 0 (B*C-A*D) with h | h
  · exact monoThreshold_variation hab (fracLine_monotoneOn hpos h) k
  · exact antiThreshold_variation hab (fracLine_antitoneOn hpos h) k



end SmoothPred.V2.PhaseBV
end

end


section
open Finset Set
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

def sx (a b ρ s : ℝ) : ℝ := s*shearTau a b ρ

def sy (W t a b ρ s : ℝ) : ℝ := t*shearTau a b ρ+b/(W*s)

private theorem sx_frac (a b ρ s : ℝ) :
    sx a b ρ s = fracLine 0 (shearTau a b ρ) 1 0 s := by
  simp [sx,fracLine,mul_comm]

private theorem sy_frac (W t a b ρ s : ℝ) (hs : s ≠ 0) :
    sy W t a b ρ s = fracLine (b/W) (t*shearTau a b ρ) 0 1 s := by
  unfold sy fracLine
  rw [zero_add,one_mul,div_mul_eq_div_div,add_div,mul_div_cancel_right₀ _ hs,add_comm]


def sTest (a b : ℕ → ℝ) (W t ρ loX hiX loY hiY : ℝ)
    (i : ℕ × (Bool × Bool)) (s : ℝ) : Bool :=
  if i.2.1 then
    if i.2.2 then decide (loY ≤ sy W t (a i.1) (b i.1) ρ s)
    else decide (sy W t (a i.1) (b i.1) ρ s ≤ hiY)
  else
    if i.2.2 then decide (loX ≤ sx (a i.1) (b i.1) ρ s)
    else decide (sx (a i.1) (b i.1) ρ s ≤ hiX)

theorem sTest_variation {l r W t ρ loX hiX loY hiY : ℝ}
    (a b : ℕ → ℝ) (hl : 0 < l) (hlr : l ≤ r)
    (i : ℕ × (Bool × Bool)) :
    eVariationOn (fun s => bitReal (sTest a b W t ρ loX hiX loY hiY i s))
      (Icc l r) ≤ 1 := by
  have hX (x : ℝ) (_ : x ∈ Icc l r) : 0 < (1:ℝ)+0*x := by simp
  have hY (x : ℝ) (hx : x ∈ Icc l r) : 0 < (0:ℝ)+1*x := by simpa using hl.trans_le hx.1
  rcases i with ⟨j,u,v⟩
  cases u <;> cases v
  · simp only [sTest,Bool.false_eq_true,ite_false,sx_frac]
    exact (fracThreshold_variation hlr hX hiX).2
  · simp only [sTest,Bool.false_eq_true,ite_false,ite_true,sx_frac]
    exact (fracThreshold_variation hlr hX loX).1
  · simp only [sTest,ite_true,Bool.false_eq_true,ite_false]
    rw [eVariationOn.congr (g := fun x => bitReal (decide (fracLine ((b j)/W)
      (t*shearTau (a j) (b j) ρ) 0 1 x ≤ hiY))) (fun x hx => by
        rw [sy_frac _ _ _ _ _ _ (ne_of_gt (hl.trans_le hx.1))])]
    exact (fracThreshold_variation hlr hY hiY).2
  · simp only [sTest,ite_true]
    rw [eVariationOn.congr (g := fun x => bitReal (decide (loY ≤ fracLine ((b j)/W)
      (t*shearTau (a j) (b j) ρ) 0 1 x))) (fun x hx => by
        rw [sy_frac _ _ _ _ _ _ (ne_of_gt (hl.trans_le hx.1))])]
    exact (fracThreshold_variation hlr hY loY).1

def allTests {ι : Type*} (S : Finset ι) (test : ι → ℝ → Bool) (ok : Bool) (s : ℝ) : Bool := by
  classical
  exact decide (ok = true ∧ ∀ i ∈ S, test i s = true)

theorem allTests_determined {ι : Type*} (S : Finset ι) (test : ι → ℝ → Bool)
    (ok : Bool) (x y : ℝ) (h : ∀ i ∈ S, test i x = test i y) :
    allTests S test ok x = allTests S test ok y := by
  apply Bool.eq_iff_iff.mpr
  simp only [allTests,decide_eq_true_eq]
  constructor
  · rintro ⟨ho,ht⟩
    exact ⟨ho,fun i hi => (h i hi).symm.trans (ht i hi)⟩
  · rintro ⟨ho,ht⟩
    exact ⟨ho,fun i hi => (h i hi).trans (ht i hi)⟩

def sRootF (K J : Finset ℕ) (a b G : ℕ → ℝ)
    (W p t ρ loX hiX loY hiY : ℝ) (ok : Bool) (s : ℝ) : ℂ :=
  if allTests (K ×ˢ (Finset.univ : Finset (Bool × Bool)))
      (sTest a b W t ρ loX hiX loY hiY) ok s
  then phase 1 0 (signedRootAngle J a b G W p s t ρ) else 0





theorem sRootF_variation (K J : Finset ℕ) (a b G : ℕ → ℝ)
    (W p t ρ loX hiX loY hiY : ℝ) (ok : Bool)
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    ∃ A B : ℝ, (∀ s : ℝ, s ≠ 0 → signedRootAngle J a b G W p s t ρ=A*s+B) ∧
      eVariationOn (sRootF K J a b G W p t ρ loX hiX loY hiY ok) (Icc l r) ≤
        ENNReal.ofReal |A| * ENNReal.ofReal (r-l) + (4*K.card : ℕ) := by
  obtain ⟨A,B,hAB⟩ := signedRootAngle_s_coeff J a b G W p t ρ
  refine ⟨A,B,hAB,?_⟩
  let S := K ×ˢ (Finset.univ : Finset (Bool × Bool))
  let test := sTest a b W t ρ loX hiX loY hiY
  let gate := allTests S test ok
  have he : Set.EqOn (sRootF K J a b G W p t ρ loX hiX loY hiY ok)
      (fun s => if gate s then phase A B s else 0) (Icc l r) := by
    intro s hs
    unfold sRootF
    change (if gate s then phase 1 0 (signedRootAngle J a b G W p s t ρ) else 0) = _
    rw [hAB _ (ne_of_gt (hl.trans_le hs.1))]
    simp [phase]
  rw [eVariationOn.congr he]
  have he' := gated_enorm_variation S test gate (phase A B) (Icc l r)
    (fun x _ y _ h => allTests_determined S test ok x y h)
    (fun s _ => by simp [← ofReal_norm,phase_norm])
  refine he'.trans (add_le_add ?_ ?_)
  · have h := lipschitz_eVariation (phase_lipschitz A B) l r
    have hc : ENNReal.ofNNReal (⟨|A|,abs_nonneg A⟩ : NNReal) = ENNReal.ofReal |A| := by
      exact (ENNReal.ofReal_eq_coe_nnreal (abs_nonneg A)).symm
    exact h.trans_eq (congrArg (fun z : ENNReal => z * ENNReal.ofReal (r-l)) hc)
  · calc
      _ ≤ (∑ j ∈ S, (1:ENNReal)) := by
        apply Finset.sum_le_sum
        intro j _
        exact sTest_variation a b hl hlr j
      _ = _ := by simp [S,Finset.card_product,Nat.mul_comm]



end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset
open scoped ENNReal BigOperators

noncomputable section
namespace SmoothPred.V2.PhaseBV



def nearTest (f : ℝ → ℝ) (eps : ℝ) (i : ℤ × Bool) (t : ℝ) : Bool :=
  if i.2 then decide ((i.1 : ℝ)-eps ≤ f t)
  else decide (f t ≤ (i.1 : ℝ)+eps)

def nearGate (I : Finset ℤ) (eps : ℝ) (f : ℝ → ℝ) (t : ℝ) : Bool := by
  classical
  exact decide (∃ k ∈ I, (k : ℝ)-eps ≤ f t ∧ f t ≤ (k : ℝ)+eps)

private theorem nearGate_determined (I : Finset ℤ) (eps : ℝ) (f : ℝ → ℝ)
    (x y : ℝ) (h : ∀ i ∈ I ×ˢ (Finset.univ : Finset Bool),
      nearTest f eps i x = nearTest f eps i y) :
    nearGate I eps f x = nearGate I eps f y := by
  classical
  have same₁ (k : ℤ) (hk : k ∈ I) :
      decide ((k : ℝ)-eps ≤ f x) = decide ((k : ℝ)-eps ≤ f y) := by
    simpa [nearTest] using h (k,true) (Finset.mem_product.mpr ⟨hk,Finset.mem_univ _⟩)
  have same₂ (k : ℤ) (hk : k ∈ I) :
      decide (f x ≤ (k : ℝ)+eps) = decide (f y ≤ (k : ℝ)+eps) := by
    simpa [nearTest] using h (k,false) (Finset.mem_product.mpr ⟨hk,Finset.mem_univ _⟩)
  unfold nearGate
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk,hlo,hhi⟩
    exact ⟨k,hk,of_decide_eq_true ((same₁ k hk).symm.trans (decide_eq_true hlo)),
      of_decide_eq_true ((same₂ k hk).symm.trans (decide_eq_true hhi))⟩
  · rintro ⟨k,hk,hlo,hhi⟩
    exact ⟨k,hk,of_decide_eq_true ((same₁ k hk).trans (decide_eq_true hlo)),
      of_decide_eq_true ((same₂ k hk).trans (decide_eq_true hhi))⟩



theorem frac_nearGate_variation {a b A B C D : ℝ} (hab : a ≤ b)
    (hpos : ∀ x ∈ Icc a b, 0 < C+D*x)
    (I : Finset ℤ) (eps : ℝ) :
    eVariationOn (fun t => bitReal (nearGate I eps (fracLine A B C D) t)) (Icc a b) ≤
      ((2*I.card : ℕ) : ℝ≥0∞) := by
  classical
  let S := I ×ˢ (Finset.univ : Finset Bool)
  have hdet := finite_gate_variation S (nearTest (fracLine A B C D) eps)
    (nearGate I eps (fracLine A B C D)) (Icc a b)
    (fun x _ y _ h => nearGate_determined I eps (fracLine A B C D) x y h)
  refine hdet.trans ?_
  calc
    _ ≤ ∑ i ∈ S, (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      rintro ⟨k,z⟩ hz
      cases z
      · simpa [nearTest] using (fracThreshold_variation hab hpos ((k : ℝ)+eps)).2
      · simpa [nearTest] using (fracThreshold_variation hab hpos ((k : ℝ)-eps)).1
    _ = _ := by simp [S,Finset.card_product,Nat.mul_comm]



theorem nearGate_iff_exists_integer {l r eps y : ℝ} (hl : l ≤ y) (hr : y ≤ r) :
    nearGate (Finset.Icc ⌈l-eps⌉ ⌊r+eps⌋) eps (fun _ => y) 0 = true ↔
      ∃ k : ℤ, |y-(k : ℝ)| ≤ eps := by
  classical
  simp only [nearGate,decide_eq_true_eq,Finset.mem_Icc,Int.ceil_le,Int.le_floor,abs_le]
  constructor
  · rintro ⟨k,hk,h1,h2⟩
    exact ⟨k,by linarith,by linarith⟩
  · rintro ⟨k,h1,h2⟩
    exact ⟨k,⟨by linarith,by linarith⟩,by linarith,by linarith⟩



end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

def rhoThreshold (A B : ℝ) (strict : Bool) (r : ℝ) : Bool :=
  if strict then decide (A+B*r<0) else decide (A+B*r≤0)

theorem rhoThreshold_variation (A B : ℝ) (strict : Bool) :
    eVariationOn (fun r => bitReal (rhoThreshold A B strict r)) (Icc 0 1) ≤ 1 := by
  have hle : (0:ℝ) ≤ 1 := by norm_num
  rcases le_total 0 B with hB|hB
  · have hmono : MonotoneOn (fun r : ℝ => A+B*r) (Icc 0 1) := by
      intro x hx y hy hxy
      exact add_le_add_right (mul_le_mul_of_nonneg_left hxy hB) A
    cases strict
    · exact (monoThreshold_variation hle hmono 0).2
    · apply bit_antiOn_variation hle
      intro x hx y hy hxy
      have h := hmono hx hy hxy
      by_cases hy' : A+B*y<0
      · have hx' := h.trans_lt hy'
        simp [rhoThreshold,bitReal,hy',hx']
      · simp [rhoThreshold,bitReal,hy']; split <;> norm_num
  · have hanti : AntitoneOn (fun r : ℝ => A+B*r) (Icc 0 1) := by
      intro x hx y hy hxy
      exact add_le_add_right (mul_le_mul_of_nonpos_left hxy hB) A
    cases strict
    · exact (antiThreshold_variation hle hanti 0).2
    · apply bit_monoOn_variation hle
      intro x hx y hy hxy
      have h := hanti hx hy hxy
      by_cases hx' : A+B*x<0
      · have hy' := h.trans_lt hx'
        simp [rhoThreshold,bitReal,hy',hx']
      · simp [rhoThreshold,bitReal,hx']; split <;> norm_num




def rhoWindowTest (A B C D eps : ℝ) (strict : Bool) (i : ℤ × Bool) (r : ℝ) : Bool :=
  if i.2 then
    rhoThreshold (((i.1:ℝ)-eps)*C-A) (((i.1:ℝ)-eps)*D-B) strict r
  else
    rhoThreshold (A-((i.1:ℝ)+eps)*C) (B-((i.1:ℝ)+eps)*D) strict r

def rhoWindow (I : Finset ℤ) (A B C D eps : ℝ) (strict : Bool) (r : ℝ) : Bool := by
  classical
  exact decide (∃ k ∈ I, rhoWindowTest A B C D eps strict (k,true) r = true ∧
    rhoWindowTest A B C D eps strict (k,false) r = true)

theorem rhoWindow_iff {I : Finset ℤ} {A B C D eps r : ℝ} (hpos : 0 < C+D*r)
    (strict : Bool) :
    rhoWindow I A B C D eps strict r = true ↔
      ∃ k ∈ I, if strict then |fracLine A B C D r-(k:ℝ)|<eps
        else |fracLine A B C D r-(k:ℝ)|≤eps := by
  cases strict
  · simp only [rhoWindow,decide_eq_true_eq,rhoWindowTest,rhoThreshold,ite_true,
      Bool.false_eq_true,ite_false,fracLine,abs_le]
    apply exists_congr
    intro k
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨hl,hu⟩
      have hL : (k:ℝ)-eps ≤ (A+B*r)/(C+D*r) :=
        (le_div_iff₀ hpos).mpr (by nlinarith)
      have hU : (A+B*r)/(C+D*r) ≤ (k:ℝ)+eps :=
        (div_le_iff₀ hpos).mpr (by nlinarith)
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨hl,hu⟩
      have hL := (le_div_iff₀ hpos).mp (show (k:ℝ)-eps ≤ (A+B*r)/(C+D*r) by linarith)
      have hU := (div_le_iff₀ hpos).mp (show (A+B*r)/(C+D*r) ≤ (k:ℝ)+eps by linarith)
      exact ⟨by nlinarith,by nlinarith⟩
  · simp only [rhoWindow,decide_eq_true_eq,rhoWindowTest,rhoThreshold,ite_true,
      Bool.false_eq_true,ite_false,fracLine,abs_lt]
    apply exists_congr
    intro k
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨hl,hu⟩
      have hL' : (k:ℝ)-eps < (A+B*r)/(C+D*r) :=
        (lt_div_iff₀ hpos).mpr (by nlinarith)
      have hU' : (A+B*r)/(C+D*r) < (k:ℝ)+eps :=
        (div_lt_iff₀ hpos).mpr (by nlinarith)
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨hl,hu⟩
      have hL := (lt_div_iff₀ hpos).mp (show (k:ℝ)-eps < (A+B*r)/(C+D*r) by linarith)
      have hU := (div_lt_iff₀ hpos).mp (show (A+B*r)/(C+D*r) < (k:ℝ)+eps by linarith)
      exact ⟨by nlinarith,by nlinarith⟩

theorem rhoWindow_variation (I : Finset ℤ) (A B C D eps : ℝ) (strict : Bool) :
    eVariationOn (fun r => bitReal (rhoWindow I A B C D eps strict r)) (Icc 0 1)
      ≤ ((2*I.card : ℕ) : ENNReal) := by
  classical
  let S := I ×ˢ (Finset.univ : Finset Bool)
  let test := rhoWindowTest A B C D eps strict
  have hdet (x y : ℝ) (h : ∀ i ∈ S, test i x=test i y) :
      rhoWindow I A B C D eps strict x=rhoWindow I A B C D eps strict y := by
    apply Bool.eq_iff_iff.mpr
    simp only [rhoWindow,decide_eq_true_eq]
    apply exists_congr
    intro k
    apply and_congr_right
    intro hk
    have htrue := h (k,true) (Finset.mem_product.mpr ⟨hk,Finset.mem_univ _⟩)
    have hfalse := h (k,false) (Finset.mem_product.mpr ⟨hk,Finset.mem_univ _⟩)
    dsimp [test] at htrue hfalse
    rw [htrue,hfalse]
  refine (finite_gate_variation S test (rhoWindow I A B C D eps strict)
    (Icc 0 1) (fun x _ y _ h => hdet x y h)).trans ?_
  calc
    _ ≤ ∑ i ∈ S, (1:ENNReal) := by
      apply Finset.sum_le_sum
      rintro ⟨k,z⟩ _
      cases z <;> simp only [test,rhoWindowTest,ite_true,Bool.false_eq_true,ite_false] <;>
        apply rhoThreshold_variation
    _ = _ := by simp [S,Finset.card_product,Nat.mul_comm]




theorem signedRho_gated_bound {ι : Type*} (S : Finset ι) (test : ι → ℝ → Bool)
    (cost : ι → ENNReal) (gate : ℝ → Bool)
    (J : Finset ℕ) (a b G : ℕ → ℝ) (W p s t : ℝ) (hs : s ≠ 0)
    (hgate : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
       (∀ i ∈ S, test i x=test i y) → gate x=gate y)
    (hcost : ∀ i ∈ S,
      eVariationOn (fun r => bitReal (test i r)) (Icc 0 1) ≤ cost i)
    (hf : ∀ i ∈ S, cost i ≠ ∞) :
    ∃ A B C : ℝ, (∀ r, signedRootAngle J a b G W p s t r = quadratic A B C r) ∧
      eVariationOn (fun r => if gate r then phase 1 0 (signedRootAngle J a b G W p s t r)
        else 0) (Icc 0 1) ≤ ENNReal.ofReal (2*|A|+|B|)+∑ i ∈ S, cost i ∧
      IntervalIntegrable (fun r => if gate r then phase 1 0 (signedRootAngle J a b G W p s t r)
        else 0) volume 0 1 := by
  obtain ⟨A,B,C,hABC⟩ := signedRootAngle_rho_coeff J a b G W p s t hs
  refine ⟨A,B,C,hABC,?_⟩
  simp_rw [hABC]
  change eVariationOn (fun r => if gate r then rhoPhase A B C r else 0) (Icc 0 1) ≤ _ ∧ _
  obtain ⟨hv,hi⟩ := gatedRho_integrable S test gate A B C hgate
    (fun i hi => ne_top_of_le_ne_top (hf i hi) (hcost i hi))
  exact ⟨hv.trans (add_le_add le_rfl (Finset.sum_le_sum hcost)),hi⟩




end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.L5Transition

def placed (U V s t ρ : ℝ) (z : ℝ × ℝ) (i : Fin 2) : ℝ :=
  realRootMatrix U V s t ρ i 0*z.1+realRootMatrix U V s t ρ i 1*z.2

theorem placed_x (U V s t ρ : ℝ) (z : ℝ × ℝ) :
    placed U V s t ρ z 0=U*sx z.1 z.2 ρ s := by
  unfold placed sx shearTau
  rw [root_first_row]
  unfold first
  ring

theorem placed_y {U V s t ρ : ℝ} (hV : V≠0) (z : ℝ × ℝ) :
    placed U V s t ρ z 1=V*sy (U*V) t z.1 z.2 ρ s := by
  unfold placed sy shearTau
  rw [root_lower_row]
  unfold lowerSlope lowerOffset
  have hden : V*(z.2/(U*V*s))=(U*s)⁻¹*z.2 := by
    rw [show U*V*s=(U*s)*V by ring,div_mul_eq_div_div,mul_div_cancel₀ _ hV,div_eq_mul_inv,mul_comm]
  rw [mul_add V (t*(z.1+ρ*z.2)) (z.2/(U*V*s)),hden]
  ring

theorem placed_root_product {U V s t ρ a b c d : ℝ} (hV : V≠0) :
    placed U V s t ρ (a,b) 0 * placed U V s t ρ (c,d) 1 =
      (U*V)*rootProduct (U*V) s t ρ a b c d := by
  rw [placed_x,placed_y hV]
  unfold sx sy rootProduct
  ring

def literalAngle (J : Finset ℕ) (a b G : ℕ → ℝ) (U V s t ρ : ℝ) : ℝ :=
  ∑ j ∈ J,
    ((placed U V s t ρ (a j,b j) 0*placed U V s t ρ (a (j+1),b (j+1)) 1)/G j -
    (placed U V s t ρ (a (j+1),b (j+1)) 0*placed U V s t ρ (a j,b j) 1)/G (j+1))

theorem literalAngle_execution (J : Finset ℕ) (a b G : ℕ → ℝ)
    {U V s t ρ δ : ℝ} (hV : V≠0) :
    signedRootAngle J a b G (U*V) (δ*U*V) s t ρ = δ*literalAngle J a b G U V s t ρ := by
  unfold signedRootAngle rootAngle literalAngle
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [placed_root_product hV,placed_root_product hV,div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem same_real_phase (J : Finset ℕ) (a b G : ℕ → ℝ)
    {U V s t ρ β : ℝ} (hV : V≠0) :
    phase 1 0 (signedRootAngle J a b G (U*V) (2*Real.pi*β*U*V) s t ρ) =
      SmoothPred.D5.e (β*literalAngle J a b G U V s t ρ) := by
  rw [literalAngle_execution J a b G hV]
  unfold phase SmoothPred.D5.e
  have h : 1*(2*Real.pi*β*literalAngle J a b G U V s t ρ)+0 =
      2*Real.pi*(β*literalAngle J a b G U V s t ρ) := by ring
  rw [h,mul_comm]

theorem realRoot_exact_arithmetic {U V u c v d : ℝ} (hU:U≠0) (hV:V≠0) (hu:u≠0)
    (hdet:u*d-c*v=1) (z : ℝ × ℝ) :
    placed U V (u/U) (v/V) (c/u) z 0 = u*z.1+c*z.2 ∧
    placed U V (u/U) (v/V) (c/u) z 1 = v*z.1+d*z.2 := by
  have h₁ : U*(u/U)=u := mul_div_cancel₀ _ hU
  have h₂ : V*(v/V)=v := mul_div_cancel₀ _ hV
  have h₃ : u*(c/u)=c := mul_div_cancel₀ _ hu
  have h₄ : v*(c/u)+u⁻¹=d := by
    field_simp
    linarith [hdet]
  constructor
  · unfold placed
    norm_num [realRootMatrix]
    rw [h₁,h₃]
  · change (V*(v/V))*z.1+(V*(v/V)*(c/u)+(U*(u/U))⁻¹)*z.2 = _
    rw [h₁,h₂,h₄]




end SmoothPred.V2.PhaseBV
end

end


section
open Finset Set
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.D5.PhysicalWalk
open SmoothPred.V2.Walk SmoothPred.V2.Count

variable {n R K J P q : ℕ} [NeZero q]

def modularChar (a : ℤ) (x : ZMod q) : ℂ :=
  e ((a:ℝ)/(q:ℝ)*(x.val:ℝ))

theorem modularChar_zero (a : ℤ) : modularChar (q:=q) a 0 = 1 := by
  unfold modularChar
  simp [e]

theorem modularChar_add (a : ℤ) (x y : ZMod q) :
    modularChar a (x+y) = modularChar a x * modularChar a y := by
  have H := (e_rational_mod q a ((x.val:ℤ)+(y.val:ℤ))).symm
  simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] at H
  unfold modularChar
  rw [H,mul_add,e_add]

theorem modularChar_norm (a : ℤ) (x : ZMod q) : ‖modularChar a x‖ = 1 := e_norm _

theorem modularChar_neg (a : ℤ) (x : ZMod q) :
    modularChar a (-x) = star (modularChar a x) := by
  have h := modularChar_add a x (-x)
  rw [add_neg_cancel,modularChar_zero] at h
  have H : star (modularChar a x) * modularChar a x = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,modularChar_norm]
    norm_num
  calc
    _ = (star (modularChar a x) * modularChar a x) * modularChar a (-x) := by rw [H,one_mul]
    _ = _ := by rw [mul_assoc,← h,mul_one]

theorem modularChar_prod_fin (a : ℤ) {N : ℕ} (m : Fin N → ZMod q) :
    (∏ j, modularChar a (m j)) = modularChar a (∑ j, m j) := by
  induction N with
  | zero => simp [modularChar_zero]
  | succ N ih =>
    rw [Fin.prod_univ_succ,Fin.sum_univ_succ,modularChar_add,ih]

private theorem realChar_prod_fin {N : ℕ} (m : Fin N → ℝ) :
    (∏ j, e (m j)) = e (∑ j, m j) := by
  induction N with
  | zero => simp [e]
  | succ N ih => rw [Fin.prod_univ_succ,Fin.sum_univ_succ,e_add,ih]

def realPlaced (U V s t ρ : ℝ) (z : Point) : ℝ × ℝ :=
  (V2.PhaseBV.placed U V s t ρ ((z.1:ℝ),(z.2:ℝ)) 0,
    V2.PhaseBV.placed U V s t ρ ((z.1:ℝ),(z.2:ℝ)) 1)

def edgeModAngle (γ : (DetOneRows (ZMod q))) (G G' : ℕ) (z z' : Point) : ZMod q :=
  modX γ z * (G:ZMod q)⁻¹ * modY γ z' -
    modX γ z' * (G':ZMod q)⁻¹ * modY γ z

def modelRealAngle (U V s t ρ : ℝ) (c : (D5.Code n R K (J+1) P)) : ℝ :=
  V2.PhaseBV.literalAngle (range n) (fun j => ((vertex c j).1:ℝ))
    (fun j => ((vertex c j).2:ℝ)) (fun j => (denom c j:ℝ)) U V s t ρ

def modelEdgeValue (ν : Fin K → ℝ) (d β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (u v : (D5.PhysicalState K J)) (k : PhysicalChoice K J) : ℂ :=
  let op := SlotOp.ofSrc (fun i => (k i).1) u.2 (fun i => (k i).2)
  op.edgeWeight (realPlaced U V s t ρ u.1) (realPlaced U V s t ρ v.1) β
    (fun x => ((slotPrefactor ν (d/x) J : ℝ):ℂ)) ξ e *
    modularChar a (edgeModAngle γ op.srcProd op.dstProd u.1 v.1)

private theorem modelPath_codeOp (c : (D5.Code n R K (J+1) P)) (j : Fin n) :
    (SlotOp.ofSrc (fun i => ((modelPath c).data.changes j i).1)
      (stateAt (modelPath c) j.val).2 (fun i => ((modelPath c).data.changes j i).2)) = codeOp c j := by
  rw [modelPath_state c j.isLt.le,modelPath_data]
  rfl

private theorem modelRealAngle_def (U V s t ρ : ℝ) (c : (D5.Code n R K (J+1) P)) :
    modelRealAngle U V s t ρ c =
      ∑ j ∈ range n,
        ((realPlaced U V s t ρ (vertex c j)).1*(realPlaced U V s t ρ (vertex c (j+1))).2/(denom c j:ℝ) -
        (realPlaced U V s t ρ (vertex c (j+1))).1*(realPlaced U V s t ρ (vertex c j)).2/(denom c (j+1):ℝ)) := by
  rfl

set_option maxHeartbeats 4000000 in
theorem modelPath_weightedProduct
    {Bands : Fin K → Set ℕ} (hDisj : ∀ i k p, p ∈ Bands i → p ∈ Bands k → i=k)
    (c : (D5.Code n R K (J+1) P)) (hSlots : ∀ j, (codeOp c j).Valid Bands)
    (ν : Fin K → ℝ) (d β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q))) :
    weightedProduct (modelEdgeValue ν d β U V s t ρ a ξ γ) (fun _ => statePrefactor ν J)
      (modelPath c) =
      coefficient ν d ξ (modularPhase a) (fun _ _ => 1) c γ *
        e (β*modelRealAngle U V s t ρ c) := by
  let X (j : ℕ) := realPlaced U V s t ρ (vertex c j)
  let f (j : ℕ) := β*((X j).1*(X (j+1)).2/(denom c j:ℝ) - (X (j+1)).1*(X j).2/(denom c (j+1):ℝ))
  let m (j : ℕ) := edgeModAngle γ (denom c j) (denom c (j+1)) (vertex c j) (vertex c (j+1))
  have hlocal (j : Fin n) :
      modelEdgeValue ν d β U V s t ρ a ξ γ (stateAt (modelPath c) j.val)
        (stateAt (modelPath c) (j.val+1)) ((modelPath c).data.changes j) =
      (((slotPrefactor ν (d/(sharedValues c j)) J:ℝ):ℂ) *
        ξ (codeOp c j).newProd * star (ξ (codeOp c j).oldProd)) *
          e (f j.val) * modularChar a (m j.val) := by
    obtain ⟨hG,hG'⟩ := codeOp_denoms c j hDisj (hSlots j)
    unfold modelEdgeValue
    dsimp only
    rw [modelPath_codeOp c j,modelPath_state c j.isLt.le,modelPath_state c j.isLt]
    simp only [X,f,m,SlotOp.edgeWeight,SlotOp.phaseArg,sharedValues,denom,hG,hG']
  have hreal : e (∑ j : Fin n, f j.val) = e (β*modelRealAngle U V s t ρ c) := by
    rw [← Finset.sum_range,modelRealAngle_def,Finset.mul_sum]
  have hm : modularChar a (∑ j : Fin n, m j.val) = modularPhase a c γ := by
    rw [← Finset.sum_range]
    rfl
  unfold weightedProduct
  simp_rw [hlocal,Finset.prod_mul_distrib,realChar_prod_fin,modularChar_prod_fin,hreal,hm]
  unfold coefficient
  rw [code_prefactors]
  simp only [labelPhase,Finset.prod_mul_distrib,Complex.ofReal_mul,Complex.ofReal_prod,mul_one]
  ring

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V2.BV SmoothPred.V2.Count SmoothPred.V5

variable {n R K J P q : ℕ} [NeZero q]

def modAverageFactor (q : ℕ) [NeZero q] : ℝ :=
  V2.Primitive.zetaTwo⁻¹ * ((Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod q)):ℝ)⁻¹)

def integralPath (a b g h : ℝ) (F : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ∫ s in a..b, rhoMean (tMean g h F) s

def drawnContribution (c : (D5.Code n R K (J+1) P)) (a : Draw P) (z : ℂ) : ℂ := by
  classical
  exact if lineDrawAllows c a then (lineDrawMass (tagSize (P:=P))) • z else 0

open scoped Classical in
theorem sum_drawnContribution {c : (D5.Code n R K (J+1) P)}
    (hprim : ∀ j ≤ n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hprime : ∀ p ∈ alphabet c, p.Prime) (z : ℂ) :
    (∑ a : Draw P, drawnContribution c a z) =
      if Compatible c then lineMass c • z else 0 := by
  classical
  have h := intrinsic_line_probability hprim hprime
  calc
    _ = ∑ a : Draw P, (if lineDrawAllows c a then lineDrawMass (tagSize (P:=P)) else 0) • z := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : lineDrawAllows c a
      · simp [drawnContribution,ha]
      · simp [drawnContribution,ha]
    _ = (∑ a : Draw P, (if lineDrawAllows c a then lineDrawMass (tagSize (P:=P)) else 0)) • z := by
      simp only [Complex.real_smul,Complex.ofReal_sum,Finset.sum_mul]
    _ = _ := by
      rw [h]
      by_cases hc : Compatible c <;> simp [hc]

set_option maxHeartbeats 3000000 in



theorem signed_model_eq_expected
    (Bands : Fin K → Set ℕ) (Extra : (D5.Code n R K (J+1) P) → Fin n → Prop)
    (hn : 0 < n) (hBands : ∀ i p, p ∈ Bands i → p.Prime)
    (ν : Fin K → ℝ) (d : ℝ) (ξ : ℕ → ℂ)
    (phaseMod discrete : (D5.Code n R K (J+1) P) → (DetOneRows (ZMod q)) → ℂ)
    (F : (D5.Code n R K (J+1) P) → (DetOneRows (ZMod q)) → ℝ → ℝ → ℝ → ℂ) (a b g h : ℝ) :
    (∑ c ∈ compatibleCodes Bands Extra, ∑ γ : (DetOneRows (ZMod q)),
      coefficient ν d ξ phaseMod discrete c γ * modelAtom a b g h q c (F c γ)) =
      modAverageFactor q • (∑ γ : (DetOneRows (ZMod q)), ∑ l : Draw P, ∑ c ∈ codes Bands Extra,
        drawnContribution c l (coefficient ν d ξ phaseMod discrete c γ * integralPath a b g h (F c γ))) := by
  classical
  let C := codes Bands Extra
  let G (c : (D5.Code n R K (J+1) P)) (γ : (DetOneRows (ZMod q))) := coefficient ν d ξ phaseMod discrete c γ
  let I (c : (D5.Code n R K (J+1) P)) (γ : (DetOneRows (ZMod q))) := integralPath a b g h (F c γ)
  let m := modAverageFactor q
  have hOrder : (∑ γ : (DetOneRows (ZMod q)), ∑ l : Draw P, ∑ c ∈ C, drawnContribution c l (G c γ * I c γ)) =
      ∑ c ∈ C, ∑ γ : (DetOneRows (ZMod q)), ∑ l : Draw P, drawnContribution c l (G c γ * I c γ) := by
    calc
      _ = ∑ γ : (DetOneRows (ZMod q)), ∑ c ∈ C, ∑ l : Draw P, drawnContribution c l (G c γ * I c γ) := by
        apply Finset.sum_congr rfl
        intro γ hγ
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  change _ = m • (∑ γ : (DetOneRows (ZMod q)), ∑ l : Draw P, ∑ c ∈ C, drawnContribution c l (G c γ * I c γ))
  rw [hOrder]
  unfold compatibleCodes
  rw [Finset.sum_filter]
  rw [show m • (∑ c ∈ C, ∑ γ : (DetOneRows (ZMod q)), ∑ l : Draw P, drawnContribution c l (G c γ * I c γ)) =
      ∑ c ∈ C, m • (∑ γ : (DetOneRows (ZMod q)), ∑ l : Draw P, drawnContribution c l (G c γ * I c γ)) by
        simp only [Complex.real_smul]; rw [Finset.mul_sum]
    ]
  apply Finset.sum_congr rfl
  intro c hc
  have hlegal := (mem_codes Bands Extra c).mp hc
  have hprime := alphabet_satisfies hn hlegal.slots hBands
  have hMass (γ : (DetOneRows (ZMod q))) := sum_drawnContribution hlegal.primitive hprime (G c γ * I c γ)
  have hMassAll : (∑ γ : (DetOneRows (ZMod q)), ∑ l : Draw P, drawnContribution c l (G c γ * I c γ)) =
      ∑ γ : (DetOneRows (ZMod q)), if Compatible c then lineMass c • (G c γ * I c γ) else 0 :=
    Finset.sum_congr rfl fun γ _ => hMass γ
  rw [hMassAll]
  by_cases hcc : Compatible c
  · simp only [hcc,ite_true,Complex.real_smul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ hγ
    simp only [G,I,m,modAverageFactor,modelAtom,integralPath,Complex.real_smul,Complex.ofReal_mul]
    ring
  · simp [hcc]

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V2.Count SmoothPred.V5

variable {n R K J P q : ℕ} [NeZero q]

def localPathGate (gate : (D5.PhysicalState K J) → Prop) (c : (D5.Code n R K (J+1) P)) : Prop :=
  ∀ j ≤ n, gate (vertex c j,listAt c j)

def modelTest (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop)
    (U V β : ℝ) (c : (D5.Code n R K (J+1) P)) (s t ρ : ℝ) : ℂ := by
  classical
  exact if localPathGate (gate s t ρ) c then e (β*modelRealAngle U V s t ρ c) else 0

theorem modelTest_norm_le_one (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop)
    (U V β : ℝ) (c : (D5.Code n R K (J+1) P)) (s t ρ : ℝ) :
    ‖modelTest gate U V β c s t ρ‖ ≤ 1 := by
  classical
  by_cases h : localPathGate (gate s t ρ) c <;> simp [modelTest,h,e_norm]

def modelMat (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop) (P : ℕ)
    (ν : Fin K → ℝ) (d β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q))) :=
  Slots.matrix (D5.PhysicalWalk.admissibleChoices (J:=J) P Bands box shared)
    (modelEdgeValue ν d β U V s t ρ a ξ γ)

def modelMoment (n R : ℕ) (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop)
    (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (draw : Draw P)
    (ν : Fin K → ℝ) (d β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q))) : ℂ :=
  let S := modelStates R (gate s t ρ) draw
  D7.wpair S (fun _ => statePrefactor ν J) (D7.positionIndicator Prod.fst (1,0))
    ((D7.applyKernel S (modelMat (J:=J) Bands box shared P ν d β U V s t ρ a ξ γ))^[n]
      (D7.positionIndicator Prod.fst (1,0)))

set_option maxHeartbeats 4500000 in
theorem modelMoment_draw_eq (hR : 1 ≤ R)
    (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop)
    (hDisj : ∀ i k p, p ∈ Bands i → p ∈ Bands k → i=k)
    (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (draw : Draw P)
    (ν : Fin K → ℝ) (d β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q))) :
    (lineDrawMass (tagSize (P:=P))) •
      modelMoment n R Bands box shared gate draw ν d β U V s t ρ a ξ γ =
      ∑ c ∈ codes (n:=n) (R:=R) (J:=J) (P:=P) Bands (slotEdge box shared),
        drawnContribution c draw (coefficient ν d ξ (modularPhase a) (fun _ _ => 1) c γ *
          modelTest gate U V β c s t ρ) := by
  classical
  let S := modelStates R (gate s t ρ) draw
  let C := codes (n:=n) (R:=R) (J:=J) (P:=P) Bands (slotEdge box shared)
  let E := modelEdgeValue (J:=J) ν d β U V s t ρ a ξ γ
  let w : (D5.PhysicalState K J) → ℝ := fun _ => statePrefactor ν J
  have hBox (u : (D5.PhysicalState K J)) (hu : u ∈ S) := ((mem_modelStates _ _ _ _).mp hu).1
  have hPrim (u : (D5.PhysicalState K J)) (hu : u ∈ S) := ((mem_modelStates _ _ _ _).mp hu).2.1
  unfold modelMoment modelMat
  rw [model_matrix_eq_signed_code_sum (n:=n) (R:=R) S Bands box shared hBox hPrim E w]
  have hC : modelCodes (n:=n) (R:=R) (J:=J) (P:=P) S Bands box shared =
      C.filter (fun c => localPathGate (gate s t ρ) c ∧ lineDrawAllows c draw) := by
    ext c
    rw [modelCodes_gate_iff hR,Finset.mem_filter,mem_codes]
    rfl
  rw [hC,Finset.sum_filter]
  simp only [Complex.real_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hlegal := (mem_codes Bands (slotEdge box shared) c).mp hc
  by_cases hgate : localPathGate (gate s t ρ) c <;> by_cases hLine : lineDrawAllows c draw
  · rw [ite_eq_left ⟨hgate,hLine⟩]
    have hE := modelPath_weightedProduct hDisj c hlegal.slots ν d β U V s t ρ a ξ γ
    rw [show Walk.weightedProduct E w (modelPath c) =
        coefficient ν d ξ (modularPhase a) (fun _ _ => 1) c γ *
            e (β*modelRealAngle U V s t ρ c) from hE]
    simp [modelTest,drawnContribution,hgate,hLine,Complex.real_smul]
  · simp [modelTest,drawnContribution,hgate,hLine]
  · simp [modelTest,drawnContribution,hgate,hLine]
  · simp [modelTest,drawnContribution,hgate,hLine]

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2

variable {n R K J P : ℕ}

def slotListOK (Bands : Fin K → Set ℕ) (L : Fin K → Fin (J+1) → ℕ) : Prop :=
  ∀ i, Function.Injective (L i) ∧ ∀ j, L i j ∈ Bands i

theorem code_lists_ok {Bands : Fin K → Set ℕ} {c : (D5.Code n R K (J+1) P)}
    (hn : 0 < n) (hSlots : ∀ j, (codeOp c j).Valid Bands) {k : ℕ} (hk : k ≤ n) :
    slotListOK Bands (listAt c k) := by
  by_cases hkn : k < n
  · let j : Fin n := ⟨k,hkn⟩
    have hs := ((codeOp c j).valid_iff_src Bands).mp (hSlots j)
    unfold slotListOK
    intro i
    rw [← codeOp_src c j]
    exact ⟨(hs i).1,(hs i).2.1⟩
  · have hk_eq : k=n := by omega
    have he : n-1+1=n := by omega
    let j : Fin n := ⟨n-1,by omega⟩
    have hr := ((codeOp c j).valid_reverse_iff Bands).mpr (hSlots j)
    have hs := ((codeOp c j).reverse.valid_iff_src Bands).mp hr
    unfold slotListOK
    intro i
    have hdst : (codeOp c j).dst = listAt c n :=
      (codeOp_dst c j).trans (congrArg (fun k : ℕ => listAt c k) he)
    rw [hk_eq,← hdst]
    exact ⟨(hs i).1,(hs i).2.1⟩

def supportedGate (Bands : Fin K → Set ℕ) (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop)
    (s t ρ : ℝ) (u : (D5.PhysicalState K J)) : Prop :=
  gate s t ρ u ∧ slotListOK Bands u.2

theorem supportedGate_modelTest_eq {Bands : Fin K → Set ℕ} {c : (D5.Code n R K (J+1) P)}
    (hn : 0 < n) (hSlots : ∀ j, (codeOp c j).Valid Bands)
    (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (U V β s t ρ : ℝ) :
    modelTest (supportedGate Bands gate) U V β c s t ρ =
      modelTest gate U V β c s t ρ := by
  have hEq : localPathGate (supportedGate Bands gate s t ρ) c ↔
      localPathGate (gate s t ρ) c := by
    constructor
    · intro h j hj
      exact (h j hj).1
    · intro h j hj
      exact ⟨h j hj,code_lists_ok hn hSlots hj⟩
  by_cases h : localPathGate (gate s t ρ) c
  · simp only [modelTest,ite_eq_left h,ite_eq_left (hEq.mpr h)]
  · simp only [modelTest,ite_eq_right h,ite_eq_right (fun hp => h (hEq.mp hp))]

end SmoothPred.V2.Intrinsic
end

end


section
namespace SmoothPred

noncomputable section

open Finset
open scoped BigOperators


def cyclicFourierCoeff (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (k : ZMod Q) : ℂ :=
  (Q : ℂ)⁻¹ * ZMod.dft F k


theorem cyclicFourier_inversion (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (z : ZMod Q) :
    F z = ∑ k : ZMod Q, cyclicFourierCoeff Q F k * ZMod.stdAddChar (z * k) := by
  have hinv : (ZMod.dft (N := Q)).symm (ZMod.dft F) = F :=
    LinearEquiv.symm_apply_apply (ZMod.dft (N := Q)) F
  rw [← congrFun hinv z, ZMod.invDFT_apply]
  simp only [smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [cyclicFourierCoeff, mul_comm k z]
  ring


theorem cyclicFourier_product (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (a b : ZMod Q) :
    F (a + b) =
      ∑ k : ZMod Q, cyclicFourierCoeff Q F k *
        (ZMod.stdAddChar (a * k) * ZMod.stdAddChar (b * k)) := by
  rw [cyclicFourier_inversion Q F (a + b)]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hchar :
      ZMod.stdAddChar ((a + b) * k) =
        ZMod.stdAddChar (a * k) * ZMod.stdAddChar (b * k) := by
    rw [add_mul]
    simpa only using
      (AddChar.map_add_eq_mul
        (ZMod.stdAddChar : AddChar (ZMod Q) ℂ) (a * k) (b * k))
  rw [hchar]


def cyclicIntegerInterval (Q : ℕ) [NeZero Q] (l u : ℤ) : ZMod Q → ℂ :=
  fun z => if l ≤ (z.val : ℤ) ∧ (z.val : ℤ) ≤ u then 1 else 0


theorem cyclicIntegerInterval_fourier
    (Q : ℕ) [NeZero Q] (l u : ℤ) (z : ZMod Q) :
    cyclicIntegerInterval Q l u z =
      ∑ k : ZMod Q,
        cyclicFourierCoeff Q (cyclicIntegerInterval Q l u) k *
          ZMod.stdAddChar (z * k) :=
  cyclicFourier_inversion Q (cyclicIntegerInterval Q l u) z







theorem cyclic_product_interval_fourier
    (Q : ℕ) [NeZero Q] (l u : ℤ)
    (encode : ℕ → ZMod Q) (m n : ℕ)
    (hindex :
      cyclicIntegerInterval Q l u (encode m + encode n) =
        if l ≤ ((m * n : ℕ) : ℤ) ∧ ((m * n : ℕ) : ℤ) ≤ u then 1 else 0) :
    (if l ≤ ((m * n : ℕ) : ℤ) ∧ ((m * n : ℕ) : ℤ) ≤ u then 1 else 0) =
      ∑ k : ZMod Q,
        cyclicFourierCoeff Q (cyclicIntegerInterval Q l u) k *
          (ZMod.stdAddChar (encode m * k) *
            ZMod.stdAddChar (encode n * k)) := by
  rw [← hindex]
  exact cyclicFourier_product Q (cyclicIntegerInterval Q l u) (encode m) (encode n)

end

end SmoothPred

end


section
namespace SmoothPred


noncomputable def logFloor (R : ℝ) (m : ℕ) : ℤ :=
  ⌊R * Real.log (m : ℝ)⌋


theorem logFloor_mul_bounds {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (R : ℝ) :
    let s := ((logFloor R m + logFloor R n : ℤ) : ℝ)
    s ≤ R * Real.log ((m * n : ℕ) : ℝ) ∧ R * Real.log ((m * n : ℕ) : ℝ) < s + 2 := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [logFloor, Int.cast_add, Nat.cast_mul, Real.log_mul hm'.ne' hn'.ne', mul_add]
  constructor
  · exact add_le_add (Int.floor_le _) (Int.floor_le _)
  · linarith [Int.lt_floor_add_one (R * Real.log (m : ℝ)),
      Int.lt_floor_add_one (R * Real.log (n : ℝ))]

private theorem scaled_log_gap {a b B R : ℝ} (ha : 0 < a)
    (hgap : 1 / 2 ≤ b - a) (hbB : b ≤ B) (hR : 8 * B ≤ R) :
    4 ≤ R * (Real.log b - Real.log a) := by
  have hb : 0 < b := by linarith
  have hR₀ : 0 ≤ R := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  have hlog' : (b - a) / b ≤ Real.log b - Real.log a := by
    rw [sub_div, div_self hb.ne']
    linarith
  calc
    (4 : ℝ) ≤ R * ((b - a) / b) := by
      rw [← mul_div_assoc, le_div_iff₀ hb]
      calc
        4 * b ≤ 4 * B := by linarith
        _ ≤ R * (1 / 2) := by linarith
        _ ≤ R * (b - a) := mul_le_mul_of_nonneg_left hgap hR₀
    _ ≤ R * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left hlog' hR₀


theorem logFloor_mul_between {m n l u : ℕ} {B R : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hl : 1 ≤ l)
    (htB : ((m * n : ℕ) : ℝ) ≤ B)
    (hlB : (l : ℝ) - 1 / 2 ≤ B) (huB : (u : ℝ) + 1 / 2 ≤ B)
    (hR : 8 * B ≤ R) :
    let s := ((logFloor R m + logFloor R n : ℤ) : ℝ)
    (l ≤ m * n ∧ m * n ≤ u) ↔
      R * Real.log ((l : ℝ) - 1 / 2) < s ∧ s < R * Real.log ((u : ℝ) + 1 / 2) := by
  let t := ((m * n : ℕ) : ℝ)
  let lo := (l : ℝ) - 1 / 2
  let hi := (u : ℝ) + 1 / 2
  let s := ((logFloor R m + logFloor R n : ℤ) : ℝ)
  change (l ≤ m * n ∧ m * n ≤ u) ↔ R * Real.log lo < s ∧ s < R * Real.log hi
  obtain ⟨hs, ht⟩ : s ≤ R * Real.log t ∧ R * Real.log t < s + 2 :=
    logFloor_mul_bounds hm hn R
  have ht₀ : 0 < t := Nat.cast_pos.mpr (Nat.mul_pos hm hn)
  have hlo₀ : 0 < lo := by
    have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    dsimp [lo]
    linarith
  have hhi₀ : 0 < hi := by dsimp [hi]; positivity
  have hl_iff : l ≤ m * n ↔ R * Real.log lo < s := by
    constructor
    · intro h
      have h' : (l : ℝ) ≤ t := Nat.cast_le.mpr h
      have hgap : 1 / 2 ≤ t - lo := by dsimp [lo]; linarith
      have hsep := scaled_log_gap hlo₀ hgap htB hR
      rw [mul_sub] at hsep
      linarith
    · intro h
      by_contra! h'
      have hcast : ((m * n : ℕ) : ℝ) + 1 ≤ (l : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h'
      have hgap : 1 / 2 ≤ lo - t := by dsimp [t, lo]; linarith
      have hsep := scaled_log_gap ht₀ hgap hlB hR
      rw [mul_sub] at hsep
      linarith
  have hu_iff : m * n ≤ u ↔ s < R * Real.log hi := by
    constructor
    · intro h
      have h' : t ≤ (u : ℝ) := Nat.cast_le.mpr h
      have hgap : 1 / 2 ≤ hi - t := by dsimp [hi]; linarith
      have hsep := scaled_log_gap ht₀ hgap huB hR
      rw [mul_sub] at hsep
      linarith
    · intro h
      by_contra! h'
      have hcast : (u : ℝ) + 1 ≤ ((m * n : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h'
      have hgap : 1 / 2 ≤ t - hi := by dsimp [t, hi]; linarith
      have hsep := scaled_log_gap hhi₀ hgap htB hR
      rw [mul_sub] at hsep
      linarith
  exact and_congr hl_iff hu_iff


theorem logFloor_mul_interval_iff {m n l u : ℕ} {C x : ℝ}
    (hC : 1 ≤ C) (hx : 8 * (C + 1) ≤ x)
    (hm : 0 < m) (hn : 0 < n) (hl : 1 ≤ l) (hlu : l ≤ u)
    (ht : ((m * n : ℕ) : ℝ) ≤ C * x) (hu : (u : ℝ) ≤ C * x) :
    let R := (⌈x ^ 2⌉ : ℝ)
    let s := logFloor R m + logFloor R n
    (l ≤ m * n ∧ m * n ≤ u) ↔
      ⌊R * Real.log ((l : ℝ) - 1 / 2)⌋ + 1 ≤ s ∧
        s ≤ ⌈R * Real.log ((u : ℝ) + 1 / 2)⌉ - 1 := by
  let R := (⌈x ^ 2⌉ : ℝ)
  let s := logFloor R m + logFloor R n
  let a := R * Real.log ((l : ℝ) - 1 / 2)
  let b := R * Real.log ((u : ℝ) + 1 / 2)
  change (l ≤ m * n ∧ m * n ≤ u) ↔ ⌊a⌋ + 1 ≤ s ∧ s ≤ ⌈b⌉ - 1
  have hx₀ : 0 ≤ x := by linarith
  have hl' : (l : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hlu
  have hs : 8 * ((C + 1) * x) ≤ R := by
    calc
      8 * ((C + 1) * x) = (8 * (C + 1)) * x := by ring
      _ ≤ x * x := mul_le_mul_of_nonneg_right hx hx₀
      _ = x ^ 2 := by ring
      _ ≤ R := Int.le_ceil _
  have hcut : (l ≤ m * n ∧ m * n ≤ u) ↔ a < (s : ℝ) ∧ (s : ℝ) < b :=
    logFloor_mul_between hm hn hl (by linarith) (by linarith) (by linarith) hs
  rw [hcut, ← Int.floor_lt, ← Int.lt_ceil]
  omega

end SmoothPred

end


section
namespace SmoothPred


theorem box_fourier {m n l u Q : ℕ} [NeZero Q] {C x : ℝ}
    (hC : 1 ≤ C) (hx : 8 * (C + 1) ≤ x)
    (hm : 0 < m) (hn : 0 < n) (hl : 1 ≤ l) (hlu : l ≤ u)
    (ht : ((m * n : ℕ) : ℝ) ≤ C * x) (hu : (u : ℝ) ≤ C * x)
    (hQ : (⌈x ^ 2⌉ : ℝ) * Real.log (C * x) < (Q : ℝ)) :
    let R := (⌈x ^ 2⌉ : ℝ)
    let L := ⌊R * Real.log ((l : ℝ) - 1 / 2)⌋ + 1
    let U := ⌈R * Real.log ((u : ℝ) + 1 / 2)⌉ - 1
    (if l ≤ m * n ∧ m * n ≤ u then (1 : ℂ) else 0) =
      ∑ k : ZMod Q, cyclicFourierCoeff Q (cyclicIntegerInterval Q L U) k *
        (ZMod.stdAddChar ((logFloor R m : ZMod Q) * k) *
          ZMod.stdAddChar ((logFloor R n : ZMod Q) * k)) := by
  let R := (⌈x ^ 2⌉ : ℝ)
  let s := logFloor R m + logFloor R n
  have hR : 0 ≤ R := (sq_nonneg x).trans (Int.le_ceil _)
  have hpos : ∀ a : ℕ, 0 < a → 0 ≤ logFloor R a := by
    intro a ha
    exact Int.floor_nonneg.mpr (mul_nonneg hR (Real.log_nonneg (by exact_mod_cast ha)))
  have hs : 0 ≤ s := add_nonneg (hpos m hm) (hpos n hn)
  have hlt : s < (Q : ℤ) := by
    have ht' : 0 < ((m * n : ℕ) : ℝ) := by positivity
    have h : (s : ℝ) < Q := (logFloor_mul_bounds hm hn R).1.trans_lt
      ((mul_le_mul_of_nonneg_left (Real.log_le_log ht' ht) hR).trans_lt hQ)
    exact_mod_cast h
  have he := logFloor_mul_interval_iff hC hx hm hn hl hlu ht hu
  dsimp only at he ⊢
  rw [← cyclicFourier_product]
  unfold cyclicIntegerInterval
  rw [← Int.cast_add, ZMod.val_intCast, Int.emod_eq_of_lt hs hlt]
  exact if_congr he rfl rfl

end SmoothPred

end


section
namespace SmoothPred



def MajorArc (Y M a : ℝ) : Prop :=
  ∃ (b : ℤ) (r : ℕ), 0 < r ∧ Int.gcd b (r : ℤ) = 1 ∧
    (r : ℝ) ≤ M ∧ |Y * (a - (b : ℝ) / (r : ℝ))| ≤ M


def TypeIApproximation (x B a : ℝ) : Prop :=
  ∃ (b : ℤ) (r : ℕ), 0 < r ∧ Int.gcd b (r : ℤ) = 1 ∧
    B ≤ (r : ℝ) ∧ (r : ℝ) ≤ x / B ∧
    |a - (b : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2


def DeepMinorArc (x R a : ℝ) : Prop :=
  TypeIApproximation x R a


def TransitionArc (x R U a : ℝ) : Prop :=
  ∃ (b : ℤ) (r : ℕ) (t : ℝ), 0 < r ∧ Int.gcd b (r : ℤ) = 1 ∧
    (r : ℝ) ≤ R ∧ |a - (b : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2 ∧
    t = x * (a - (b : ℝ) / (r : ℝ)) ∧
    a = (b : ℝ) / (r : ℝ) + t / x ∧ |t| ≤ 2 * R ∧ U < max (r : ℝ) |t|

theorem majorArc_iff_phase {Y M a : ℝ} (hY : Y ≠ 0) :
    MajorArc Y M a ↔
      ∃ (b : ℤ) (r : ℕ) (t : ℝ), 0 < r ∧ Int.gcd b (r : ℤ) = 1 ∧
        (r : ℝ) ≤ M ∧ |t| ≤ M ∧ a = (b : ℝ) / (r : ℝ) + t / Y := by
  constructor
  · rintro ⟨b, r, hr, hcop, hden, hphase⟩
    refine ⟨b, r, Y * (a - (b : ℝ) / (r : ℝ)), hr, hcop, hden, hphase, ?_⟩
    rw [mul_div_cancel_left₀ _ hY]
    ring
  · rintro ⟨b, r, t, hr, hcop, hden, ht, ha⟩
    refine ⟨b, r, hr, hcop, hden, ?_⟩
    rw [ha, add_sub_cancel_left, mul_comm Y, div_mul_cancel₀ _ hY]
    exact ht



theorem scaled_dirichlet (a : ℝ) {x S : ℝ} (hS : 0 < S) (hSx : S ≤ x) :
    ∃ (b : ℤ) (r : ℕ), 0 < r ∧ Int.gcd b (r : ℤ) = 1 ∧
      (r : ℝ) ≤ x / S ∧ |a - (b : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2 ∧
      |x * (a - (b : ℝ) / (r : ℝ))| ≤ S := by
  let Q := x / S
  have hx : 0 < x := hS.trans_le hSx
  have hQ : 1 ≤ Q := (one_le_div hS).mpr hSx
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  obtain ⟨q, hq, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le a (Nat.floor_pos.mpr hQ)
  have hrpos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
  have hrone : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have hrden : (q.den : ℝ) ≤ Q :=
    (Nat.cast_le.mpr hden).trans (Nat.floor_le hQpos.le)
  have hfloor : Q ≤ (⌊Q⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one Q).le
  have herror : |a - (q : ℝ)| ≤ 1 / (Q * (q.den : ℝ)) :=
    hq.trans (one_div_le_one_div_of_le (mul_pos hQpos hrpos)
      (mul_le_mul_of_nonneg_right hfloor hrpos.le))
  have herrorSq : |a - (q : ℝ)| ≤ 1 / (q.den : ℝ) ^ 2 := by
    rw [pow_two]
    exact herror.trans (one_div_le_one_div_of_le (mul_pos hrpos hrpos)
      (mul_le_mul_of_nonneg_right hrden hrpos.le))
  have hQle : Q ≤ Q * (q.den : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrone hQpos.le
  have herrorScale : |a - (q : ℝ)| ≤ S / x := by
    calc
      |a - (q : ℝ)| ≤ 1 / (Q * (q.den : ℝ)) := herror
      _ ≤ 1 / Q := one_div_le_one_div_of_le hQpos hQle
      _ = S / x := one_div_div x S
  have hphase : |x * (a - (q : ℝ))| ≤ S := by
    rw [abs_mul, abs_of_pos hx]
    calc
      x * |a - (q : ℝ)| ≤ x * (S / x) :=
        mul_le_mul_of_nonneg_left herrorScale hx.le
      _ = S := by rw [mul_comm x, div_mul_cancel₀ _ hx.ne']
  rw [Rat.cast_def] at herrorSq hphase
  exact ⟨q.num, q.den, q.pos, q.reduced, hrden, herrorSq, hphase⟩

private theorem phase_le_at_global_scale {x Y T z S : ℝ} (hx : 0 < x) (hY : 0 ≤ Y)
    (hscale : Y / x ≤ T) (hphase : |x * z| ≤ S) : |Y * z| ≤ T * S := by
  have hrescale : |Y * z| = (Y / x) * |x * z| := by
    rw [abs_mul Y z, abs_mul x z, abs_of_nonneg hY, abs_of_pos hx,
      ← mul_assoc, div_mul_cancel₀ _ hx.ne']
  rw [hrescale]
  exact (mul_le_mul_of_nonneg_left hphase (div_nonneg hY hx.le)).trans
    (mul_le_mul_of_nonneg_right hscale ((abs_nonneg (x * z)).trans hphase))


theorem typeI_approximation_of_not_majorArc {a x Y B M T : ℝ} (hY : 0 ≤ Y)
    (hB : 1 ≤ B) (hBx : B ≤ x) (hscale : Y / x ≤ T)
    (hBM : B ≤ M) (hBT : T * B ≤ M) (hminor : ¬ MajorArc Y M a) :
    TypeIApproximation x B a := by
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨b, r, hr, hcop, hden, herror, hphase⟩ := scaled_dirichlet a hBpos hBx
  have hlow : B ≤ (r : ℝ) := by
    by_contra! hlt
    have hglobal := phase_le_at_global_scale (hBpos.trans_le hBx) hY hscale hphase
    exact hminor ⟨b, r, hr, hcop, hlt.le.trans hBM, hglobal.trans hBT⟩
  exact ⟨b, r, hr, hcop, hlow, hden, herror⟩


theorem transition_or_deep_of_not_majorArc {a x Y R M T U : ℝ} (hY : 0 ≤ Y)
    (hR : 1 ≤ R) (hRx : R ≤ x) (hscale : Y / x ≤ T)
    (hUM : U ≤ M) (hUT : T * U ≤ M) (hminor : ¬ MajorArc Y M a) :
    TransitionArc x R U a ∨ DeepMinorArc x R a := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hx : 0 < x := hRpos.trans_le hRx
  obtain ⟨b, r, hr, hcop, hden, herror, hphase⟩ := scaled_dirichlet a hRpos hRx
  rcases le_or_gt R (r : ℝ) with hdeep | htransition
  · exact Or.inr ⟨b, r, hr, hcop, hdeep, hden, herror⟩
  · let t := x * (a - (b : ℝ) / (r : ℝ))
    have ha : a = (b : ℝ) / (r : ℝ) + t / x := by
      dsimp only [t]
      rw [mul_div_cancel_left₀ _ hx.ne']
      ring
    have hlower : U < max (r : ℝ) |t| := by
      by_contra! hmax
      have hrU : (r : ℝ) ≤ U := (le_max_left (r : ℝ) |t|).trans hmax
      have htU : |t| ≤ U := (le_max_right (r : ℝ) |t|).trans hmax
      have hglobal := phase_le_at_global_scale (z := a - (b : ℝ) / (r : ℝ)) hx hY hscale htU
      exact hminor ⟨b, r, hr, hcop, hrU.trans hUM, hglobal.trans hUT⟩
    exact Or.inl ⟨b, r, t, hr, hcop, htransition.le, herror, rfl, ha,
      hphase.trans (by linarith), hlower⟩



theorem frequency_cover (a : ℝ) {x Y B R M T U : ℝ} (hY : 0 ≤ Y)
    (hB : 1 ≤ B) (hBR : B ≤ R) (hx : 2 * R ≤ x) (hscale : Y / x ≤ T)
    (hBM : B ≤ M) (hBT : T * B ≤ M) (hUM : U ≤ M) (hUT : T * U ≤ M) :
    MajorArc Y M a ∨
      (TypeIApproximation x B a ∧ (TransitionArc x R U a ∨ DeepMinorArc x R a)) := by
  by_cases hmajor : MajorArc Y M a
  · exact Or.inl hmajor
  · have hR : 1 ≤ R := hB.trans hBR
    have hRx : R ≤ x := by linarith
    exact Or.inr ⟨typeI_approximation_of_not_majorArc hY hB (hBR.trans hRx)
      hscale hBM hBT hmajor, transition_or_deep_of_not_majorArc hY hR hRx
      hscale hUM hUT hmajor⟩

end SmoothPred

end
