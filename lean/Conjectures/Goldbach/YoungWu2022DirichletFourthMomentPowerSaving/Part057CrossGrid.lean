import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part056CrossPhysical
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part050AspectGainRegular
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part039AnnularDistinctCross
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut

-- CrossGrid
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
namespace HurwitzCrossBox

def cut (p i:ℕ):ℕ:=min (p-1) (2^i/2)
def levels (p:ℕ):=range (hurwitzModularDepth p+1)
def indices (p:ℕ):Finset HurwitzCrossIndex:=
  (levels p)×ˢ(levels p)×ˢ(levels p)×ˢ(levels p)

def whole (p:ℕ):HurwitzCrossBox:=⟨0,p-1,0,p-1,0,p-1,0,p-1⟩

theorem cut_mono (p:ℕ):Monotone (cut p):=by
  intro a b ab
  unfold cut;gcongr

theorem cut_end {p:ℕ} (pp:0<p):cut p (hurwitzModularDepth p+1)=p-1:=by
  have cap:p^2<2^hurwitzModularDepth p:=Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have h:p≤p^2:=by rw [sq];exact Nat.le_mul_of_pos_right _ pp
  rw [cut,pow_succ,min_eq_left];omega

theorem cut_sum {p:ℕ} (pp:0<p) (F:ℕ→ℂ):
    ∑i∈levels p,∑k∈Ioc (cut p i) (cut p (i+1)),F k=∑k∈Ioc 0 (p-1),F k:=by
  have e (n:ℕ):∑i∈range n,∑k∈Ioc (cut p i) (cut p (i+1)),F k=∑k∈Ioc 0 (cut p n),F k:=by
    induction n with
    | zero=>simp [cut,Ioc_self]
    | succ n ih=>
      rw [sum_range_succ,ih]
      exact sum_Ioc_consecutive _ (Nat.zero_le _) (cut_mono p (Nat.le_succ _))
  simpa only [levels,cut_end pp] using e (hurwitzModularDepth p+1)

theorem cardinal {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ},0<p → ((indices p).card:ℝ)≤C*(p:ℝ)^ε:=by
  obtain ⟨D,d0,f⟩:=hurwitz_modular_depth (show 0<ε/4 by positivity)
  refine ⟨(D+1)^4,by positivity,?_⟩
  intro p pp
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have g:1≤(p:ℝ)^(ε/4):=one_le_rpow (by exact_mod_cast pp) (by positivity)
  have e:(hurwitzModularDepth p:ℝ)+1≤(D+1)*(p:ℝ)^(ε/4):=by linarith only [g,f pp]
  simp only [indices,levels,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [show ∀x:ℝ,x*(x*(x*x))=x^4 by intro;ring]
  exact (pow_le_pow_left₀ (by positivity) e 4).trans_eq (by rw [mul_pow,←rpow_mul_natCast pr.le];push_cast;ring_nf)

end HurwitzCrossBox

end YoungWu
end

-- CrossSectors
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu.HurwitzCrossBox

structure Separated (I:HurwitzCrossBox) (p:ℕ):Prop extends I.Valid p where
  bx':I.b≤I.x
  ya:I.Y≤I.A
  dx':I.X≤2*I.x
  dA':I.B≤2*I.A

def Wide (I:HurwitzCrossBox) (p:ℕ):Prop:=
  (I.b:ℝ)*I.Y*(p:ℝ)^(6/7:ℝ)≤(I.x:ℝ)*I.A

def Small (I:HurwitzCrossBox) (p:ℕ):Prop:=
  (I.b:ℝ)*I.X*I.Y*I.B≤((p:ℝ)^(1-1/14:ℝ))^2

structure Middle (I:HurwitzCrossBox) (p:ℕ):Prop extends I.Separated p where
  far:¬I.Near p
  balanced₁:¬I.Slender p
  balanced₂:¬I.swap.Slender p
  middle:¬I.Wide p
  large:¬I.Small p

end YoungWu.HurwitzCrossBox
end

-- CrossSmoothSupport
section
open Real Finset
open scoped Classical
namespace YoungWu

structure HurwitzCrossBox.Support (I:HurwitzCrossBox) (p:ℕ) (H K V U:ℝ):Prop where
  ab:I.a<I.b
  AB:I.A<I.B
  xx:I.x<I.X
  yy:I.y<I.Y
  da:I.b≤2*(I.a+1)
  dA:I.B≤2*(I.A+1)
  dx:I.X≤2*(I.x+1)
  dy:I.Y≤2*(I.y+1)
  bp:I.b<p
  Bp:I.B<p
  xp:I.X<p
  yp:I.Y<p
  Ka:K<((I.a+1:ℕ):ℝ)
  VA:V<((I.A+1:ℕ):ℝ)
  Hx:H<((I.x+1:ℕ):ℝ)
  Uy:U<((I.y+1:ℕ):ℝ)
  bK:(I.b:ℝ)≤2*K
  BV:(I.B:ℝ)≤2*V
  XH:(I.X:ℝ)≤2*H
  YU:(I.Y:ℝ)≤2*U
  ta:0<I.a → I.b≤2*I.a
  tA:0<I.A → I.B≤2*I.A
  tx:0<I.x → I.X≤2*I.x
  ty:0<I.y → I.Y≤2*I.y

noncomputable def hurwitzCrossWindowSum (p:ℕ) (H K V U:ℝ) (f:ℕ→ℕ→ℕ→ℕ→ℂ):ℂ:=
  (HurwitzCrossBox.whole p).value (fun k l h j=>
    (hurwitzOrbitWindow (h/H):ℂ)*(hurwitzOrbitWindow (k/K):ℂ)*
    (hurwitzOrbitWindow (l/V):ℂ)*(hurwitzOrbitWindow (j/U):ℂ)*f k l h j)

noncomputable def hurwitzCrossSmoothScale (n:ℕ):ℝ:=(1/2)*(6/5)^n

def hurwitzCrossSmoothDepth (p:ℕ):ℕ:=4*(hurwitzModularDepth p+1)

def hurwitzCrossSmoothIndices (p:ℕ):Finset HurwitzCrossIndex:=
  let S:=range (hurwitzCrossSmoothDepth p)
  S×ˢS×ˢS×ˢS

theorem hurwitz_cross_smooth_pos (n:ℕ):0<hurwitzCrossSmoothScale n:=by
  unfold hurwitzCrossSmoothScale;positivity

theorem hurwitz_cross_smooth_half (n:ℕ):1/2≤hurwitzCrossSmoothScale n:=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

end YoungWu
end

-- RAZ2Base
section
namespace YoungWu.Band

abbrev Matrix := ℕ → ℕ → ℕ → ℕ → ℂ

def OnBoxes (N : ℕ) (H K V U : ℝ) (F : Matrix) (B : ℝ) : Prop :=
  ∀ I : HurwitzCrossBox, I.Support N H K V U → ‖I.value F‖ ≤ B

noncomputable def rawF (p : ℕ) [Fact p.Prime] (κ : ℕ) : Matrix :=
  fun k v h u => ((p-1:ℕ):ℂ)⁻¹ *
    primeParityKernel (p:=p) ((h:ZMod p)*(v:ZMod p)) ((k:ZMod p)*(u:ZMod p)) (fun j => if j = κ then 1 else 0)

noncomputable def upperBandMode (p : ℕ) (H K V U : ℝ) : ℝ :=
  min 1 (Real.sqrt (H*V/(K*U))/(p:ℝ)^(3/7:ℝ))

end YoungWu.Band
end

-- CrossSmoothAverage
section
open Real Finset MeasureTheory Filter
open scoped Classical
namespace YoungWu
open private sharp_meas from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part050AspectGainRegular

set_option maxHeartbeats 700000 in
private structure Band (p:ℕ) (Q:ℝ) (a b:ℕ):Prop where
  ab:a<b
  db:b≤2*(a+1)
  bp:b<p
  lo:Q<((a+1:ℕ):ℝ)
  hi:(b:ℝ)≤2*Q
  tight:0<a→b≤2*a

set_option maxHeartbeats 700000 in
private noncomputable def avg (p:ℕ) (Q:ℝ) (g:ℕ→ℂ):ℂ:=
  ∑n∈Ioc 0 (p-1),(hurwitzOrbitWindow (n/Q):ℂ)*g n

set_option maxHeartbeats 700000 in
private theorem band_sum {p:ℕ} {Q D:ℝ} (qp:0<Q) (g:ℕ→ℂ) (d0:0≤D)
    (bd:∀a b:ℕ,Band p Q a b→‖∑n∈Ioc a b,g n‖≤D) (u:ℝ):
    ‖∑n∈Ioc 0 (p-1),hurwitzOrbitSharpWindow (n/Q) u*g n‖≤D:=by
  let c:=hurwitzOrbitCut u
  let L:=c*Q
  let R:=(6/5)*c*Q
  let a:=⌊L⌋₊
  let b:=min (p-1) ⌊R⌋₊
  obtain ⟨cl,ch⟩:=(hurwitz_orbit_cut_mem u)
  have cp:0<c:=lt_of_lt_of_le (by norm_num: (0:ℝ)<9/8) cl
  have l0:0≤L:=by dsimp only [L];positivity
  have r0:0≤R:=by dsimp only [R];positivity
  have sel:Ioc a b=(Ioc 0 (p-1)).filter (fun n:ℕ=>(n:ℝ)/Q∈Set.Ioc c ((6/5)*c)):=by
    ext n
    simp only [mem_Ioc,mem_filter,Set.mem_Ioc,lt_div_iff₀ qp,div_le_iff₀ qp]
    rw [← Nat.floor_lt l0,← Nat.le_floor_iff r0]
    dsimp only [a,b];omega
  have eq:(∑n∈Ioc 0 (p-1),hurwitzOrbitSharpWindow (n/Q) u*g n)=∑n∈Ioc a b,g n:=by
    rw [sel,sum_filter]
    simp only [hurwitzOrbitSharpWindow,c,ite_mul,one_mul,zero_mul]
  rw [eq]
  by_cases ab:a<b
  · have bp:b<p:=by dsimp only [b] at ab ⊢;omega
    have la:L<((a+1:ℕ):ℝ):=(Nat.floor_lt l0).mp (Nat.lt_succ_self _)
    have br:(b:ℝ)≤R:=(Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le r0)
    have qt:Q≤L:=le_mul_of_one_le_left qp.le (le_trans (by norm_num: (1:ℝ)≤9/8) cl)
    have rq:R≤2*Q:=by
      apply mul_le_mul_of_nonneg_right _ qp.le
      change 6/5*c≤2
      have t:c≤5/4:=ch
      linarith
    have bound:5*b≤6*(a+1):=by
      have h:(5:ℝ)*b≤6*((a+1:ℕ):ℝ):=by
        have r:5*R=6*L:=by dsimp only [R,L];ring
        linarith only [r,br,la]
      exact_mod_cast h
    exact bd a b ⟨ab,by omega,bp,qt.trans_lt la,br.trans rq,by omega⟩
  · have empty:Ioc a b=∅:=by ext n;simp only [mem_Ioc,notMem_empty,iff_false];omega
    rw [empty,sum_empty,norm_zero];exact d0

set_option maxHeartbeats 700000 in
private theorem avg_bound {p:ℕ} {Q D:ℝ} (qp:0<Q) (g:ℕ→ℂ) (d0:0≤D)
    (bd:∀a b:ℕ,Band p Q a b→‖∑n∈Ioc a b,g n‖≤D):‖avg p Q g‖≤D:=by
  have ii (n:ℕ) (_:n∈Ioc 0 (p-1)):
      Integrable (fun u=>hurwitzOrbitSharpWindow (n/Q) u*g n) hurwitzOrbitCutMeasure:=by
    have sm:Measurable (hurwitzOrbitSharpWindow (n/Q)):=
      sharp_meas.comp (measurable_const.prodMk measurable_id)
    apply Integrable.mul_const
    apply (integrable_const (1:ℝ)).mono' sm.aestronglyMeasurable
    apply Eventually.of_forall;intro u
    unfold hurwitzOrbitSharpWindow
    split <;>simp
  have e:avg p Q g=∫u,∑n∈Ioc 0 (p-1),hurwitzOrbitSharpWindow (n/Q) u*g n ∂hurwitzOrbitCutMeasure:=by
    rw [integral_finsetSum _ ii]
    simp only [avg,integral_mul_const,hurwitz_orbit_window_average]
  rw [e]
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=hurwitzOrbitCutMeasure)
      (Eventually.of_forall (band_sum qp g d0 bd)))

set_option maxHeartbeats 700000 in
private theorem sum_avg (p:ℕ) (Q:ℝ) (S:Finset ℕ) (g:ℕ→ℕ→ℂ):
    (∑n∈S,avg p Q (g n))=avg p Q (fun m=>∑n∈S,g n m):=by
  unfold avg
  rw [sum_comm]
  simp only [mul_sum]

set_option maxHeartbeats 700000 in
private theorem nested (p:ℕ) (H K V U:ℝ) (f:ℕ→ℕ→ℕ→ℕ→ℂ):
    hurwitzCrossWindowSum p H K V U f=
      avg p K (fun k=>avg p V (fun l=>avg p H (fun h=>avg p U (f k l h)))):=by
  simp only [hurwitzCrossWindowSum,HurwitzCrossBox.whole,HurwitzCrossBox.value,avg,mul_sum]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro h _
  apply sum_congr rfl;intro j _
  ring

set_option maxHeartbeats 700000 in
private theorem reverse_sum (S T P Q:Finset ℕ) (f:ℕ→ℕ→ℕ→ℕ→ℂ):
    (∑j∈Q,∑h∈P,∑l∈T,∑k∈S,f k l h j)=∑k∈S,∑l∈T,∑h∈P,∑j∈Q,f k l h j:=by
  simp_rw [sum_comm (s:=T) (t:=S),sum_comm (s:=P) (t:=S)]
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  simp_rw [sum_comm (s:=P) (t:=T)]
  rw [sum_comm]
  simp_rw [sum_comm (s:=Q) (t:=P)]

set_option maxHeartbeats 700000 in
theorem hurwitz_cross_window_bound {p:ℕ} {H K V U D:ℝ} (hp:0<H) (kp:0<K) (vp:0<V) (up:0<U)
    (f:ℕ→ℕ→ℕ→ℕ→ℂ) (d0:0≤D)
    (bd:∀I:HurwitzCrossBox,I.Support p H K V U→‖I.value f‖≤D):
    ‖hurwitzCrossWindowSum p H K V U f‖≤D:=by
  rw [nested]
  apply avg_bound kp _ d0
  intro a b k
  simp_rw [sum_avg]
  apply avg_bound vp _ d0
  intro A B l
  simp_rw [sum_avg]
  apply avg_bound hp _ d0
  intro x X h
  simp_rw [sum_avg]
  apply avg_bound up _ d0
  intro y Y j
  rw [reverse_sum _ _ _ _ f]
  exact bd ⟨a,b,A,B,x,X,y,Y⟩ ⟨k.ab,l.ab,h.ab,j.ab,k.db,l.db,h.db,j.db,
    k.bp,l.bp,h.bp,j.bp,k.lo,l.lo,h.lo,j.lo,k.hi,l.hi,h.hi,j.hi,k.tight,l.tight,h.tight,j.tight⟩

end YoungWu
end

-- BandRadial
section
open Complex MeasureTheory Finset

namespace YoungWu.Band

variable {κ q d e : ℕ} [NeZero q] {H K V U T a t σ ρ B : ℝ} {z : ℂ} {ι : Type*}

noncomputable def angularCost (u t : ℝ) : ℝ := Real.exp (|t+u|+|t-u|)
noncomputable def half (t : ℝ) : ℝ := Real.exp (-(1/2)*t^2)

theorem angularCost_nonneg (u t : ℝ) : 0 ≤ angularCost u t := (Real.exp_pos _).le
theorem half_nonneg (t : ℝ) : 0 ≤ half t := (Real.exp_pos _).le

theorem gaussian_absorb (u t : ℝ) :
    Real.exp (-u^2) * Real.exp (-t^2) * angularCost u t ≤ Real.exp 4 * half u * half t := by
  simp only [angularCost,half,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have p := abs_add_le t u
  have m : |t-u| ≤ |t| + |u| := by simpa [sub_eq_add_neg] using abs_add_le t (-u)
  have x := sq_nonneg (|u|-2)
  have y := sq_nonneg (|t|-2)
  nlinarith [sq_abs u,sq_abs t]

theorem integrable_half : Integrable half :=
  integrable_exp_neg_mul_sq (b:=1/2) (by norm_num)

theorem bound_radial_test (hk : κ ≤ 1) (sp : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {d : ℕ}, 0 < d →
      ∀ {H K : ℝ}, 0 < H → 0 < K → ∀ {z : ℂ}, |z.re| ≤ 1/2 →
      ∀ (S : Finset ι) (v : ι → Pair) (c : ι → ℂ),
      (∀ i∈S, 0 < (v i).1 ∧ 0 < (v i).2) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ t : ℝ,
        ‖∑ i∈S, c i * profile H K (v i) z (vertical σ t)‖ ≤ B * angularCost z.im t) →
      ‖∑ i∈S, c i * physical q κ (stretch d (v i)) z‖ ≤
        C * charge q d H K z.re σ * B * half z.im := by
  obtain ⟨D,f,h⟩ := prefactor_bound hk sp
  have gn : 0 ≤ ∫ t : ℝ, half t := integral_nonneg half_nonneg
  refine ⟨D*Real.exp 4*(∫ t : ℝ, half t),by positivity,?_⟩
  intro q _ d dp H K hp kp z hz S v c pos B bp bound
  have ch := charge_nonneg q d hp kp z.re σ
  let A := D * charge q d H K z.re σ * B * Real.exp 4 * half z.im
  have point (t : ℝ) : ‖prefactor κ q d H K z (vertical σ t) *
      ∑ i∈S, c i * profile H K (v i) z (vertical σ t)‖ ≤ A * half t := by
    rw [norm_mul]
    apply (mul_le_mul (h q dp hp kp hz t) (bound t) (norm_nonneg _) (by positivity)).trans
    calc
      _ = D * charge q d H K z.re σ * B *
          (Real.exp (-z.im^2)*Real.exp (-t^2)*angularCost z.im t) := by ring
      _ ≤ D * charge q d H K z.re σ * B * (Real.exp 4 * half z.im * half t) :=
        mul_le_mul_of_nonneg_left (gaussian_absorb _ _) (by positivity)
      _ = _ := by unfold A;ring
  have hb := norm_integral_le_of_norm_le (integrable_half.const_mul A)
    (Filter.Eventually.of_forall point)
  rw [radial_test hk q dp hp kp S v c pos hz sp]
  rw [integral_const_mul] at hb
  exact hb.trans_eq (by unfold A;ring)

def dilation (d e : ℕ) (v : Quad) : Quad := (stretch d v.1, stretch e v.2)

def Positive (v : Quad) : Prop :=
  (0 < v.1.1 ∧ 0 < v.1.2) ∧ (0 < v.2.1 ∧ 0 < v.2.2)

noncomputable def packet (H K V U : ℝ) (v : Quad) (z w r : ℂ) : ℂ :=
  profile H K v.1 z w * profile V U v.2 z r

theorem bound_box_test (hk : κ ≤ 1) (sp : 0 < σ) (rp : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {d e : ℕ}, 0 < d → 0 < e →
      ∀ {H K V U : ℝ}, 0 < H → 0 < K → 0 < V → 0 < U → ∀ {z : ℂ}, |z.re| ≤ 1/2 →
      ∀ (S : Finset ι) (v : ι → Quad) (c : ι → ℂ), (∀ i∈S, Positive (v i)) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ t r : ℝ,
        ‖∑ i∈S, c i * packet H K V U (v i) z (vertical σ t) (vertical ρ r)‖ ≤
          B * angularCost z.im t * angularCost z.im r) →
      ‖∑ i∈S, c i * box q κ (dilation d e (v i)) z‖ ≤
        C * charge q d H K z.re σ * charge q e V U z.re ρ * B * Real.exp (-z.im^2) := by
  obtain ⟨D,f,h⟩ := bound_radial_test (ι:=ι) hk sp
  obtain ⟨E,g,k⟩ := bound_radial_test (ι:=ι) hk rp
  refine ⟨D*E,by positivity,?_⟩
  intro q _ d e dp ep H K V U hp kp vp up z hz S v c pos B bp bound
  have ch := charge_nonneg q e vp up z.re ρ
  have hf := half_nonneg z.im
  let A := E * charge q e V U z.re ρ * B * half z.im
  let c₁ (i : ι) := c i * physical q κ (stretch e (v i).2) z
  have stage (t : ℝ) :
      ‖∑ i∈S, c₁ i * profile H K (v i).1 z (vertical σ t)‖ ≤ A * angularCost z.im t := by
    let c₂ (i : ι) := c i * profile H K (v i).1 z (vertical σ t)
    have b (r : ℝ) :
        ‖∑ i∈S, c₂ i * profile V U (v i).2 z (vertical ρ r)‖ ≤
        B * angularCost z.im t * angularCost z.im r := by
      simpa only [packet,c₂,mul_assoc] using bound t r
    have l := k q ep vp up hz S (fun i => (v i).2) c₂ (fun i m => (pos i m).2)
      (mul_nonneg bp (angularCost_nonneg z.im t)) b
    have fe (i : ι) :
        c₁ i * profile H K (v i).1 z (vertical σ t) = c₂ i * physical q κ (stretch e (v i).2) z :=
      mul_right_comm _ _ _
    simp_rw [fe]
    exact l.trans_eq (by unfold A;ring)
  have all := h q dp hp kp hz S (fun i => (v i).1) c₁ (fun i m => (pos i m).1)
    (by unfold A;positivity : 0 ≤ A) stage
  have fe (i : ι) : c i * box q κ (dilation d e (v i)) z =
      c₁ i * physical q κ (stretch d (v i).1) z := by
    dsimp only [box,dilation,c₁];ring
  simp_rw [fe]
  have sqh : half z.im * half z.im = Real.exp (-z.im^2) := by
    unfold half;rw [←Real.exp_add];congr 1;ring
  exact all.trans_eq (by unfold A;rw [← sqh];ring)

end YoungWu.Band

namespace YoungWu.Band

variable {κ q d e : ℕ} [NeZero q] {H K V U T a t σ ρ B : ℝ} {ι : Type*}

noncomputable def testAt (T : ℝ) (q κ d e : ℕ) (S : Finset ι) (v : ι → Quad) (c : ι → ℂ)
    (z : ℂ) : ℂ :=
  (T:ℂ)^(2*z) * (∑ i∈S, c i * box q κ (dilation d e (v i)) z) / z

theorem edge_test (hk : κ ≤ 1) (tp : 0 < T) (ha : |a| ≤ 1/2) (an : a ≠ 0)
    (S : Finset ι) (v : ι → Quad) (c : ι → ℂ) :
    (∑ i∈S, c i * edge T a (box q κ (dilation d e (v i)))) =
      avg a (testAt T q κ d e S v c) := by
  let g (i : ι) (t : ℝ) := c i * ((T:ℂ)^(2*vertical a t) *
    box q κ (dilation d e (v i)) (vertical a t) / vertical a t)
  have hi (i : ι) (_ : i∈S) : Integrable (g i) :=
    (((box_strip hk (dilation d e (v i))).tilt tp).pole_int ha an).const_mul _
  calc
    _ = (2*(Real.pi:ℂ))⁻¹ * (∑ i∈S, ∫ t : ℝ, g i t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [edge,avg,g]
      rw [integral_const_mul];ring
    _ = _ := by
      rw [← integral_finsetSum S hi,avg]
      congr 1
      refine integral_congr_ae (.of_forall fun t => ?_)
      dsimp only
      rw [testAt,Finset.mul_sum,Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by unfold g;ring

def PowerTest (S : Finset ι) (v : ι → Quad) (c : ι → ℂ)
    (H K V U a σ ρ B : ℝ) : Prop :=
  ∀ u t r : ℝ,
    ‖∑ i∈S, c i * packet H K V U (v i) (vertical a u) (vertical σ t) (vertical ρ r)‖ ≤
      B * angularCost u t * angularCost u r

theorem transfer (hk : κ ≤ 1) (ha : |a| ≤ 1/2) (an : a ≠ 0) (sp : 0 < σ) (rp : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] {d e : ℕ}, 0 < d → 0 < e →
      ∀ {H K V U T : ℝ}, 0 < H → 0 < K → 0 < V → 0 < U → 0 < T →
      ∀ (S : Finset ι) (v : ι → Quad) (c : ι → ℂ), (∀ i∈S, Positive (v i)) →
      ∀ {B : ℝ}, 0 ≤ B → PowerTest S v c H K V U a σ ρ B →
      ‖∑ i∈S, c i * edge T a (box q κ (dilation d e (v i)))‖ ≤
        C * T^(2*a) * charge q d H K a σ * charge q e V U a ρ * B := by
  obtain ⟨D,f,h⟩ := bound_box_test (ι:=ι) hk sp rp
  have gn : 0 ≤ ∫ t : ℝ, Real.exp (-t^2) := integral_nonneg fun _ => (Real.exp_pos _).le
  have ap := abs_pos.mpr an
  refine ⟨‖(2*(Real.pi:ℂ))⁻¹‖ * D * (∫ t : ℝ, Real.exp (-t^2))/|a|,by positivity,?_⟩
  intro q _ d e dp ep H K V U T hp kp vp up tp S v c pos B bp bound
  let A := T^(2*a) * (D * charge q d H K a σ * charge q e V U a ρ * B)/|a|
  have m := charge_nonneg q d hp kp a σ
  have n := charge_nonneg q e vp up a ρ
  have point (u : ℝ) : ‖testAt T q κ d e S v c (vertical a u)‖ ≤ A * Real.exp (-u^2) := by
    have b := h q dp ep hp kp vp up (z:=vertical a u) (by simpa using ha) S v c pos bp
      (by simpa only [vertical_im] using bound u)
    rw [vertical_re,vertical_im] at b
    have l : |a| ≤ ‖vertical a u‖ := by simpa using abs_re_le_norm (vertical a u)
    have t0 : (2*vertical a u).re = 2*a := by rw [two_mul,add_re,vertical_re,two_mul]
    rw [testAt,norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos tp,t0]
    calc
      _ ≤ T^(2*a) * (D * charge q d H K a σ * charge q e V U a ρ * B * Real.exp (-u^2))/|a| := by
        gcongr
      _ = _ := by unfold A;ring
  have gi : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
    simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
  have hb := norm_integral_le_of_norm_le (gi.const_mul A) (Filter.Eventually.of_forall point)
  rw [integral_const_mul] at hb
  rw [edge_test hk tp ha an S v c,avg,norm_mul]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by unfold A;ring)

end YoungWu.Band

open Complex Finset
open scoped Classical

namespace YoungWu.Band

variable {p q d e κ : ℕ} [Fact p.Prime]
  {H K V U T a σ ρ B : ℝ}

def switch (i : Quad) : Quad := (i.1, (i.2.2,i.2.1))

def grid (p : ℕ) : Finset Quad :=
  let X := hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
  X ×ˢ X

noncomputable def pairCut (H K : ℝ) (v : Pair) : ℂ :=
  (hurwitzOrbitWindow ((v.1:ℝ)/H):ℂ) * (hurwitzOrbitWindow ((v.2:ℝ)/K):ℂ)

noncomputable def signed (p : ℕ) [Fact p.Prime] (H K V U : ℝ) (b : Bool) (i : Quad) : ℂ :=
  hurwitzFkmKernel (hurwitzHeckeSignedUnit p b) i.1.2 i.1.1 i.2.1 i.2.2 *
    (pairCut H K i.1 * pairCut V U (switch i).2)

theorem grid_positive (p : ℕ) (i : Quad) (h : i∈grid p) : Positive (switch i) := by
  simp only [grid] at h
  have l := mem_product.mp (mem_filter.mp (mem_product.mp h).1).1
  have r := mem_product.mp (mem_filter.mp (mem_product.mp h).2).1
  exact ⟨⟨(mem_Ioc.mp l.1).1,(mem_Ioc.mp l.2).1⟩,
    (mem_Ioc.mp r.2).1,(mem_Ioc.mp r.1).1⟩

theorem power_left (a σ u t : ℝ) :
    1/2+vertical σ t+vertical a u = vertical (1/2+σ+a) (t+u) := by
  unfold vertical;push_cast;ring

theorem power_right (a σ u t : ℝ) :
    1/2+vertical σ t-vertical a u = vertical (1/2+σ-a) (t-u) := by
  unfold vertical;push_cast;ring

theorem packet_flex (p : ℕ) [Fact p.Prime] (hp : 0 < H) (kp : 0 < K)
    (vp : 0 < V) (up : 0 < U) (b : Bool) (a σ ρ u t r : ℝ) :
    (∑ i∈grid p, signed p H K V U b i *
      packet H K V U (switch i) (vertical a u) (vertical σ t) (vertical ρ r)) =
    (Real.sqrt (H*K*V*U):ℂ) * hurwitzRTFlexCell p H K V U b
      (vertical (1/2+σ+a) (t+u)) (vertical (1/2+σ-a) (t-u))
      (vertical (1/2+ρ+a) (r+u)) (vertical (1/2+ρ-a) (r-u)) := by
  have nz : (Real.sqrt (H*K*V*U):ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [grid,hurwitzRTFlexCell,Finset.sum_product]
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ nz]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [signed,packet,pairCut,profile,switch,axis,power_left,power_right,hurwitzRTFlexWeight]
  ring

def FlexTest (p : ℕ) [Fact p.Prime] (H K V U : ℝ) (b : Bool) (a σ ρ B : ℝ) : Prop :=
  ∀ i j k l : ℝ, ‖hurwitzRTFlexCell p H K V U b (vertical (1/2+σ+a) i)
      (vertical (1/2+σ-a) j) (vertical (1/2+ρ+a) k) (vertical (1/2+ρ-a) l)‖ ≤
    B * Real.exp (|i|+|j|+|k|+|l|)

theorem flex_test {b : Bool} (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (h : FlexTest p H K V U b a σ ρ B) :
    PowerTest (grid p) switch (signed p H K V U b) H K V U a σ ρ
      (Real.sqrt (H*K*V*U)*B) := by
  intro u t r
  rw [packet_flex p hp kp vp up,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (h _ _ _ _) (Real.sqrt_nonneg _)).trans_eq
  rw [show |t+u|+|t-u|+|r+u|+|r-u| = (|t+u|+|t-u|)+(|r+u|+|r-u|) by ring,
    Real.exp_add]
  unfold angularCost;ring

noncomputable def divisorPrice (σ : ℝ) (d : ℕ) : ℝ := (d:ℝ)^(-(1+2*σ))

theorem divisor_sum (sp : 0 < σ) : Summable (divisorPrice σ) :=
  Real.summable_nat_rpow.mpr (by linarith)

theorem charge_eq (q : ℕ) [NeZero q] (dp : 0 < d) (hp : 0 < H) (kp : 0 < K)
    (a σ : ℝ) :
    charge q d H K a σ * Real.sqrt (H*K) =
      divisorPrice σ d * (H/K)^(-a) * (H*K/q)^(-σ) := by
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have dr : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have rt := Real.sqrt_pos.mpr (mul_pos hp kp)
  have u : ((d:ℝ)^2*(H*K))^(-(1/2:ℝ)) = ((d:ℝ)*Real.sqrt (H*K))⁻¹ := by
    rw [Real.rpow_neg (by positivity),←Real.sqrt_eq_rpow,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq dr.le]
  have v : ((d:ℝ)^2*(H*K)/q)^(-σ) = (d:ℝ)^(-(2*σ)) * (H*K/q)^(-σ) := by
    rw [mul_div_assoc,Real.mul_rpow (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast_mul dr.le]
    norm_num [mul_neg]
  rw [charge,mul_assoc ((d:ℝ)^2) H K,u,v,divisorPrice,
    show -(1+2*σ) = -1 + -(2*σ) by ring,Real.rpow_add dr,Real.rpow_neg_one]
  field_simp

theorem angle_eq (tp : 0 < T) (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (a : ℝ) :
    (T^2*K*U/(H*V))^a = T^(2*a) * (H/K)^(-a) * (V/U)^(-a) := by
  have e : T^2*K*U/(H*V) = T^2*(H/K)⁻¹*(V/U)⁻¹ := by field_simp
  rw [e,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (sq_nonneg _) (by positivity),
    ←Real.rpow_natCast_mul tp.le,←Real.rpow_neg_eq_inv_rpow,
    ←Real.rpow_neg_eq_inv_rpow]
  norm_num

theorem charges (q : ℕ) [NeZero q] (dp : 0 < d) (ep : 0 < e)
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U) (tp : 0 < T)
    (a σ ρ B C : ℝ) :
    C * T^(2*a) * charge q d H K a σ * charge q e V U a ρ * (Real.sqrt (H*K*V*U)*B) =
    C * (T^2*K*U/(H*V))^a * (H*K/q)^(-σ) * (V*U/q)^(-ρ) * B *
      (divisorPrice σ d * divisorPrice ρ e) := by
  rw [mul_assoc (H*K) V U,Real.sqrt_mul (mul_pos hp kp).le,angle_eq tp hp kp vp up]
  calc
    _ = C * T^(2*a) * (charge q d H K a σ * Real.sqrt (H*K)) *
        (charge q e V U a ρ * Real.sqrt (V*U)) * B := by ring
    _ = _ := by rw [charge_eq q dp hp kp,charge_eq q ep vp up];ring

noncomputable def flexEdge (p : ℕ) [Fact p.Prime] (κ : ℕ) (H K V U T a : ℝ)
    (b : Bool) (d e : ℕ) : ℂ :=
  ∑ i∈grid p, signed p H K V U b i * edge T a (box p κ (dilation d e (switch i)))

theorem flex_transfer (hk : κ ≤ 1) (ha : |a| ≤ 1/2) (an : a ≠ 0) (sp : 0 < σ) (rp : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {d e : ℕ}, 0 < d → 0 < e →
      ∀ {H K V U T : ℝ}, 0 < H → 0 < K → 0 < V → 0 < U → 0 < T →
      ∀ (b : Bool) {B : ℝ}, 0 ≤ B → FlexTest p H K V U b a σ ρ B →
      ‖flexEdge p κ H K V U T a b d e‖ ≤
        C * (T^2*K*U/(H*V))^a * (H*K/p)^(-σ) * (V*U/p)^(-ρ) * B *
          (divisorPrice σ d * divisorPrice ρ e) := by
  obtain ⟨C,c,h⟩ := transfer (ι:=Quad) hk ha an sp rp
  refine ⟨C,c,?_⟩
  intro p _ d e dp ep H K V U T hp kp vp up tp b B bp g
  exact (h p dp ep hp kp vp up tp (grid p) switch (signed p H K V U b) (grid_positive p)
    (mul_nonneg (Real.sqrt_nonneg _) bp) (flex_test hp kp vp up g)).trans_eq
    (charges p dp ep hp kp vp up tp a σ ρ B C)

end YoungWu.Band

open Real

namespace YoungWu.Band

variable {κ p d e : ℕ} [Fact p.Prime] {H K V U a q τ : ℝ}

noncomputable def turn (q H K V U : ℝ) :=
  if H*V ≤ K*U*q^(5/7:ℝ) then -(1/2:ℝ) else (1/2:ℝ)

theorem turn_cases (q H K V U : ℝ) :
    turn q H K V U = -(1/2) ∨ turn q H K V U = 1/2 := by
  unfold turn;split <;> simp

theorem lower_choice (po : 1 ≤ q) (hp : 0 < H) (kp : 0 < K)
    (vp : 0 < V) (up : 0 < U) (hi : H*V ≤ K*U*q^(6/7:ℝ)) :
    ∃ x : ℝ, 5/14 ≤ x ∧ x ≤ 3/7 ∧ H*V ≤ K*U*q^(2*x) ∧
      ((q^(5/14:ℝ))^2*K*U/(H*V))^(turn q H K V U) * q^((x-1/2)/2) ≤ q^(-(1/14):ℝ) := by
  have pp := zero_lt_one.trans_le po
  have sq : (q^(5/14:ℝ))^2 = q^(5/7:ℝ) := by
    rw [←Real.rpow_mul_natCast pp.le];norm_num
  rw [sq]
  unfold turn
  split
  next small =>
    refine ⟨5/14,le_rfl,by norm_num,by norm_num; exact small,?_⟩
    have r : 1 ≤ q^(5/7:ℝ)*K*U/(H*V) := by
      rw [one_le_div (mul_pos hp vp)]
      linarith only [small]
    rw [show ((5/14:ℝ)-1/2)/2= -(1/14) by norm_num]
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos r (by norm_num))
  next large =>
    have bounds : H*V/(K*U) ∈ Set.Icc (q^(2*(5/14:ℝ))) (q^(2*(3/7:ℝ))) := by
      rw [show 2*(5/14:ℝ)=5/7 by norm_num,show 2*(3/7:ℝ)=6/7 by norm_num]
      refine ⟨(le_div_iff₀ (mul_pos kp up)).mpr ?_,(div_le_iff₀ (mul_pos kp up)).mpr ?_⟩
      · linarith only [not_le.mp large]
      linarith only [hi]
    have c : Continuous (fun x : ℝ => q^(2*x)) :=
      continuous_const.rpow (continuous_const.mul continuous_id) (fun _ => .inl pp.ne')
    obtain ⟨x,⟨l,r⟩,hx⟩ := intermediate_value_Icc (by norm_num : (5/14:ℝ)≤3/7)
      c.continuousOn bounds
    change q^(2*x) = H*V/(K*U) at hx
    have eq : H*V = K*U*q^(2*x) := by rw [hx];field_simp
    refine ⟨x,l,r,eq.le,?_⟩
    have angle : q^(5/7:ℝ)*K*U/(H*V)=q^((5/7:ℝ)-2*x) := by
      rw [Real.rpow_sub pp,hx];field_simp
    rw [angle,←Real.rpow_mul pp.le,←Real.rpow_add pp]
    exact Real.rpow_le_rpow_of_exponent_le po (by linarith)

theorem radial_price (pp : 0 < q) (hp : 1/2 ≤ H) (kp : 1/2 ≤ K) (tp : 0 < τ) :
    (H*K/q)^(-τ) ≤ 4^τ * q^τ := by
  have hn : 0 < H := by linarith
  have kn : 0 < K := by linarith
  rw [Real.rpow_neg_eq_inv_rpow,inv_div,←Real.mul_rpow (by norm_num) pp.le]
  apply Real.rpow_le_rpow (by positivity) _ tp.le
  rw [div_le_iff₀ (mul_pos hn kn)]
  have m : 1/4 ≤ H*K := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left m pp.le]

end YoungWu.Band

open Complex Finset
open scoped Classical
open private YoungWu.expand_inj YoungWu.expand_range from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

namespace YoungWu.Band

variable {p : ℕ} [Fact p.Prime] {T : ℝ}

def visible (v : Quad) : Prop :=
  Positive v ∧ v.1.1.Coprime v.1.2 ∧ v.2.1.Coprime v.2.2

def indexSet : Set (Quad × Pair) := {i | visible i.1 ∧ 0 < i.2.1 ∧ 0 < i.2.2}

def expandPair (i : indexSet) : Quad := dilation i.1.2.1 i.1.2.2 i.1.1

private def firstIndex (i : indexSet) : HurwitzSecondIndex :=
  ⟨(i.1.2.1,i.1.1.1),i.2.2.1,i.2.1.1.1.1,i.2.1.1.1.2,i.2.1.2.1⟩

private def lastIndex (i : indexSet) : HurwitzSecondIndex :=
  ⟨(i.1.2.2,i.1.1.2),i.2.2.2,i.2.1.1.2.1,i.2.1.1.2.2,i.2.1.2.2⟩

theorem expand_injective : Function.Injective expandPair := by
  intro i j h
  have l : hurwitzSecondExpand (firstIndex i) = hurwitzSecondExpand (firstIndex j) :=
    congrArg Prod.fst h
  have r : hurwitzSecondExpand (lastIndex i) = hurwitzSecondExpand (lastIndex j) :=
    congrArg Prod.snd h
  have e := congrArg Subtype.val (YoungWu.expand_inj l)
  have f := congrArg Subtype.val (YoungWu.expand_inj r)
  have a := congrArg Prod.snd e
  have b := congrArg Prod.snd f
  have c := congrArg Prod.fst e
  have d := congrArg Prod.fst f
  exact Subtype.ext (Prod.ext (Prod.ext a b) (Prod.ext c d))

theorem in_expansion (v : Quad) (h : Positive v) : v∈Set.range expandPair := by
  obtain ⟨x,hx⟩ := YoungWu.expand_range h.1.1 h.1.2
  obtain ⟨y,hy⟩ := YoungWu.expand_range h.2.1 h.2.2
  have hx' : hurwitzSecondExpand x = v.1 := hx
  have hy' : hurwitzSecondExpand y = v.2 := hy
  let i : indexSet := ⟨((x.1.2,y.1.2),(x.1.1,y.1.1)),
    ⟨⟨⟨x.2.2.1,x.2.2.2.1⟩,y.2.2.1,y.2.2.2.1⟩,x.2.2.2.2,y.2.2.2.2⟩,x.2.1,y.2.1⟩
  exact ⟨i,Prod.ext hx' hy'⟩

theorem scale_pairKernel (p : ℕ) [Fact p.Prime] (v : Quad) (d e : ℕ) (f : ℕ → ℂ) :
    pairKernel p (dilation d e v) f =
      if (d:ZMod p)=0 ∨ (e:ZMod p)=0 then 0 else pairKernel p v f := by
  let u := (d:ZMod p)*(e:ZMod p)
  have l : top p (dilation d e v) = u * top p v := by
    simp only [top,dilation,stretch,u,Nat.cast_mul];ring
  have r : bottom p (dilation d e v) = u * bottom p v := by
    simp only [bottom,dilation,stretch,u,Nat.cast_mul];ring
  rw [pairKernel,l,r]
  by_cases h : (d:ZMod p)=0 ∨ (e:ZMod p)=0
  · have z : u=0 := mul_eq_zero.mpr h
    simp [z,h,primeParityKernel]
  have un : u≠0 := fun e => h (mul_eq_zero.mp e)
  have eq (x y : ZMod p) : u*x=u*y ↔ x=y := mul_right_inj' un
  rw [ite_eq_right h,pairKernel]
  simp only [primeParityKernel,mul_eq_zero,or_iff_right un,←mul_neg,eq]

noncomputable def grouped (p : ℕ) [Fact p.Prime] (T : ℝ) (i : Quad × Pair) : ℂ :=
  if i∈indexSet then
    if (i.2.1:ZMod p)=0 ∨ (i.2.2:ZMod p)=0 then 0
    else pairKernel p i.1 (fun κ => side p T κ (dilation i.2.1 i.2.2 i.1))
  else 0

theorem side_reindex (p : ℕ) [Fact p.Prime] (tp : 0 < T) :
    HasSum (grouped p T) (sideTotal p T) := by
  have zero (v : Quad) (hv : v∉Set.range expandPair) : sideTerm p T v = 0 := by
    by_cases h : top p v = 0 ∨ bottom p v = 0
    · simp [sideTerm,pairKernel,primeParityKernel,h]
    obtain ⟨l,r⟩ := not_or.mp h
    refine (hv (in_expansion v ?_)).elim
    refine ⟨⟨Nat.pos_of_ne_zero ?_,Nat.pos_of_ne_zero ?_⟩,Nat.pos_of_ne_zero ?_,Nat.pos_of_ne_zero ?_⟩
    · intro e;exact l (by simp [top,e])
    · intro e;exact r (by simp [bottom,e])
    · intro e;exact l (by simp [top,e])
    · intro e;exact r (by simp [bottom,e])
  have hs : Function.support (grouped p T) ⊆ indexSet := by
    intro i h
    by_contra n
    exact h (by simp [grouped,n])
  have base : HasSum (sideTerm p T) (sideTotal p T) := (sideTerm_sum p tp).hasSum
  have s := (expand_injective.hasSum_iff (f:=sideTerm p T) zero).mpr base
  apply (hasSum_subtype_iff_of_support_subset hs).mp
  apply s.congr_fun
  intro i
  simp only [Function.comp_apply,grouped,ite_eq_left i.property,sideTerm,expandPair,scale_pairKernel]

noncomputable def primitiveSide (p : ℕ) [Fact p.Prime] (T : ℝ) (v : Quad) :=
  ∑' j, grouped p T (v,j)

theorem primitive_sum (p : ℕ) [Fact p.Prime] (tp : 0 < T) :
    HasSum (primitiveSide p T) (sideTotal p T) := by
  have h := side_reindex p tp
  exact h.prod_fiberwise (fun v => (h.summable.prod_factor v).hasSum)

end YoungWu.Band

open Complex Finset

namespace YoungWu.Band

noncomputable def column (H : ℝ) (s : ℂ) (n : ℕ) : ℂ := axis s ((n:ℝ)/H)

noncomputable def columnFactor (s : ℝ) : ℝ := 3 + 2*|s|

theorem column_price (s : ℂ) :
    1+2*‖s‖ ≤ columnFactor s.re * Real.exp |s.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im s
  have n := abs_nonneg s.re
  have m := abs_nonneg s.im
  unfold columnFactor
  nlinarith [Real.add_one_le_exp |s.im|]

theorem column_variation {A B : ℕ} {H : ℝ} {s : ℂ}
    (hp : 0 < H) (sp : 0 < s.re) (ab : A < B) (lo : H < ((A+1:ℕ):ℝ)) (hi : (B:ℝ) ≤ 2*H) :
    hurwitzWindowVariation A B (column H s) ≤ columnFactor s.re * Real.exp |s.im| := by
  have sn : -s ≠ 0 := neg_ne_zero.mpr (by intro e;simp [e] at sp)
  have cap (t : ℝ) (ht : H ≤ t) : 1 ≤ t/H := (one_le_div hp).mpr ht
  have endb : ‖column H s B‖ ≤ 1 := by
    have b := cap B (lo.le.trans (Nat.cast_le.mpr ab))
    rw [column,axis_norm (zero_lt_one.trans_le b)]
    exact Real.rpow_le_one_of_one_le_of_nonpos b (neg_nonpos.mpr sp.le)
  have step (i : ℕ) (mem : i∈Ioc A (B-1)) :
      ‖column H s (i+1)-column H s i‖ ≤ (1/H)*‖s‖ := by
    have l : H ≤ (i:ℝ) := lo.le.trans (Nat.cast_le.mpr (mem_Ioc.mp mem).1)
    let f (x : ℝ) := ((x/H:ℝ):ℂ)^(-s)
    let g (x : ℝ) := (1/H) • (-s*((x/H:ℝ):ℂ)^(-s-1))
    have der (x : ℝ) (hx : (i:ℝ) ≤ x) : HasDerivAt f (g x) x := by
      have xh : 0 < x/H := zero_lt_one.trans_le (cap x (l.trans hx))
      have d := hasDerivAt_ofReal_cpow_const xh.ne' sn
      simpa only [f,g,Function.comp_def] using d.scomp x (h:=fun y : ℝ => y/H) ((hasDerivAt_id' x).div_const H)
    have b := norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (a:=(i:ℝ)) (b:=(i:ℝ)+1)
      (f':=g) (fun x hx => (der x hx.1).hasDerivWithinAt)
      (C:=(1/H)*‖s‖) (fun x hx => ?_) ((i:ℝ)+1) ⟨by linarith,le_rfl⟩
    · simpa [f,column,axis] using b
    have u := cap x (l.trans hx.1)
    dsimp only [g]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/H),norm_mul,norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le u),sub_re,neg_re,one_re]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos u (by linarith))) (by positivity)
  have size : ((Ioc A (B-1)).card:ℝ) ≤ 2*H := by
    apply le_trans _ hi
    exact_mod_cast (by simp;omega : (Ioc A (B-1)).card ≤ B)
  apply le_trans _ (column_price s)
  apply (add_le_add endb (sum_le_sum step)).trans
  rw [sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ (1/H)*‖s‖)).trans_eq
  field_simp

theorem prefix_support {N : ℕ} {H K V U : ℝ} {I : HurwitzCrossBox}
    (m : I.Support N H K V U) {k v h u : ℕ}
    (k' : k∈Ioc I.a I.b) (v' : v∈Ioc I.A I.B)
    (h' : h∈Ioc I.x I.X) (u' : u∈Ioc I.y I.Y) :
    (HurwitzCrossBox.mk I.a k I.A v I.x h I.y u).Support N H K V U := by
  obtain ⟨ak,kb⟩ := mem_Ioc.mp k'
  obtain ⟨av,vb⟩ := mem_Ioc.mp v'
  obtain ⟨ah,hb⟩ := mem_Ioc.mp h'
  obtain ⟨au,ub⟩ := mem_Ioc.mp u'
  exact ⟨ak,av,ah,au,kb.trans m.da,vb.trans m.dA,hb.trans m.dx,ub.trans m.dy,
    kb.trans_lt m.bp,vb.trans_lt m.Bp,hb.trans_lt m.xp,ub.trans_lt m.yp,
    m.Ka,m.VA,m.Hx,m.Uy,(Nat.cast_le.mpr kb).trans m.bK,(Nat.cast_le.mpr vb).trans m.BV,
    (Nat.cast_le.mpr hb).trans m.XH,(Nat.cast_le.mpr ub).trans m.YU,
    fun l => kb.trans (m.ta l),fun l => vb.trans (m.tA l),
    fun l => hb.trans (m.tx l),fun l => ub.trans (m.ty l)⟩

theorem block_swap (A B C D : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ k∈A,∑ v∈B,∑ h∈C,∑ u∈D,f k v h u) =
      ∑ h∈C,∑ u∈D,∑ k∈A,∑ v∈B,f k v h u := by
  simp_rw [sum_comm (s:=B) (t:=C),sum_comm (s:=B) (t:=D)]
  rw [sum_comm (s:=A) (t:=C)]
  simp_rw [sum_comm (s:=A) (t:=D)]

end YoungWu.Band

namespace YoungWu.Band

set_option maxHeartbeats 1500000 in
theorem weighted_rectangle {N : ℕ} {H K V U B : ℝ} {F : Matrix} {I : HurwitzCrossBox}
    (m : I.Support N H K V U) (bp : 0 ≤ B) (b : OnBoxes N H K V U F B)
    (f g l r : ℕ → ℂ) :
    ‖I.value (fun k v h u => (f k*g v)*((l h*r u)*F k v h u))‖ ≤
      B * hurwitzWindowVariation I.x I.X l * hurwitzWindowVariation I.y I.Y r *
        hurwitzWindowVariation I.a I.b f * hurwitzWindowVariation I.A I.B g := by
  let G (k v : ℕ) := ∑ h∈Ioc I.x I.X,∑ u∈Ioc I.y I.Y,(l h*r u)*F k v h u
  let P := B * hurwitzWindowVariation I.x I.X l * hurwitzWindowVariation I.y I.Y r
  have p0 : 0 ≤ P := mul_nonneg (mul_nonneg bp (hurwitz_window_variation_nonneg ..))
    (hurwitz_window_variation_nonneg ..)
  have inner (k : ℕ) (km : k∈Ioc I.a I.b) (v : ℕ) (vm : v∈Ioc I.A I.B) :
      ‖∑ k'∈Ioc I.a k,∑ v'∈Ioc I.A v,G k' v'‖ ≤ P := by
    let W (h u : ℕ) := ∑ k'∈Ioc I.a k,∑ v'∈Ioc I.A v,F k' v' h u
    have small (h : ℕ) (hm : h∈Ioc I.x I.X) (u : ℕ) (um : u∈Ioc I.y I.Y) :
        ‖∑ h'∈Ioc I.x h,∑ u'∈Ioc I.y u,W h' u'‖ ≤ B := by
      unfold W
      rw [block_swap]
      have y := b _ (prefix_support m km vm hm um)
      simpa only [HurwitzCrossBox.value] using y
    unfold G
    rw [block_swap]
    simpa only [W,mul_sum] using hurwitz_rectangle_abel I.x I.X I.y I.Y l r W bp small
  simpa only [HurwitzCrossBox.value,G,P,mul_sum] using
    hurwitz_rectangle_abel I.a I.b I.A I.B f g G p0 inner

theorem weighted_window {N : ℕ} {H K V U B : ℝ} {F : Matrix}
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (bp : 0 ≤ B) (b : OnBoxes N H K V U F B)
    {s t i j : ℂ} (sp : 0 < s.re) (tp : 0 < t.re) (ip : 0 < i.re) (jp : 0 < j.re) :
    ‖hurwitzCrossWindowSum N H K V U (fun k v h u =>
        (column K t k * column V i v) * ((column H s h * column U j u) * F k v h u))‖ ≤
      B * (columnFactor s.re * Real.exp |s.im|) * (columnFactor j.re * Real.exp |j.im|) *
        (columnFactor t.re * Real.exp |t.im|) * (columnFactor i.re * Real.exp |i.im|) := by
  apply hurwitz_cross_window_bound hp kp vp up _ (by unfold columnFactor;positivity)
  intro I m
  apply (weighted_rectangle m bp b (column K t) (column V i) (column H s) (column U j)).trans
  have c₁ := column_variation hp sp m.xx m.Hx m.XH
  have c₂ := column_variation up jp m.yy m.Uy m.YU
  have c₃ := column_variation kp tp m.ab m.Ka m.bK
  have c₄ := column_variation vp ip m.AB m.VA m.BV
  have n₁ := hurwitz_window_variation_nonneg I.x I.X (column H s)
  have n₂ := hurwitz_window_variation_nonneg I.y I.Y (column U j)
  have n₃ := hurwitz_window_variation_nonneg I.a I.b (column K t)
  have n₄ := hurwitz_window_variation_nonneg I.A I.B (column V i)
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left c₁ bp)
    c₂ n₂ (by unfold columnFactor;positivity)) c₃ n₃ (by unfold columnFactor;positivity))
      c₄ n₄ (by unfold columnFactor;positivity)

def rawGrid (N : ℕ) : Finset Quad :=
  let X := (Ioc 0 (N-1)) ×ˢ (Ioc 0 (N-1))
  X ×ˢ X

def transpose (v : Quad) : Quad := ((v.2.1,v.1.1),(v.1.2,v.2.2))

noncomputable def rawCoefficient (H K V U : ℝ) (F : Matrix) (v : Quad) : ℂ :=
  F v.1.1 v.1.2 v.2.1 v.2.2 * pairCut H K (transpose v).1 * pairCut V U (transpose v).2

theorem raw_positive (N : ℕ) (v : Quad) (m : v∈rawGrid N) : Positive (transpose v) := by
  simp only [rawGrid] at m
  obtain ⟨l,r⟩ := mem_product.mp m
  have x := mem_product.mp l
  have y := mem_product.mp r
  exact ⟨⟨(mem_Ioc.mp y.1).1,(mem_Ioc.mp x.1).1⟩,(mem_Ioc.mp x.2).1,(mem_Ioc.mp y.2).1⟩

theorem weighted_eq (N : ℕ) (H K V U : ℝ) (F : Matrix) (z w y : ℂ) :
    (∑ i∈rawGrid N,rawCoefficient H K V U F i * packet H K V U (transpose i) z w y) =
    hurwitzCrossWindowSum N H K V U (fun k v h u =>
      (column K (1/2+w-z) k * column V (1/2+y+z) v) *
        ((column H (1/2+w+z) h * column U (1/2+y-z) u) * F k v h u)) := by
  simp only [rawGrid,Finset.sum_product,hurwitzCrossWindowSum,HurwitzCrossBox.whole,HurwitzCrossBox.value]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro v _
  apply sum_congr rfl;intro h _
  apply sum_congr rfl;intro u _
  dsimp only [rawCoefficient,packet,transpose,profile,pairCut,column]
  ring

noncomputable def loss (a σ ρ : ℝ) : ℝ :=
  columnFactor (1/2+σ+a) * columnFactor (1/2+σ-a) *
  columnFactor (1/2+ρ+a) * columnFactor (1/2+ρ-a)

theorem raw_power_test {N : ℕ} {H K V U B a σ ρ : ℝ} {F : Matrix}
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U) (bp : 0 ≤ B)
    (b : OnBoxes N H K V U F B) (ha : |a| ≤ 1/2) (sp : 0 < σ) (rp : 0 < ρ) :
    PowerTest (rawGrid N) transpose (rawCoefficient H K V U F) H K V U a σ ρ (B*loss a σ ρ) := by
  intro u t r
  obtain ⟨l,h⟩ := abs_le.mp ha
  rw [weighted_eq]
  apply (weighted_window hp kp vp up bp b
    (s:=1/2+vertical σ t+vertical a u) (t:=1/2+vertical σ t-vertical a u)
    (i:=1/2+vertical ρ r+vertical a u) (j:=1/2+vertical ρ r-vertical a u)
    (by simp;linarith) (by simp;linarith) (by simp;linarith) (by simp;linarith)).trans_eq
  simp only [power_left,power_right,vertical_re,vertical_im,loss,angularCost,Real.exp_add]
  ring

end YoungWu.Band

namespace YoungWu.Band

noncomputable def rectangularEdge (q κ N : ℕ) (H K V U T a : ℝ) (d e : ℕ) (F : Matrix) : ℂ :=
  ∑ i∈rawGrid N, rawCoefficient H K V U F i *
    edge T a (box q κ (dilation d e (transpose i)))

theorem rectangle_transfer {κ : ℕ} {a σ ρ : ℝ} (hk : κ ≤ 1)
    (ha : |a| ≤ 1/2) (an : a ≠ 0) (sp : 0 < σ) (rp : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ) {d e : ℕ}, 0 < d → 0 < e →
      ∀ {H K V U T : ℝ}, 0 < H → 0 < K → 0 < V → 0 < U → 0 < T →
      ∀ (F : Matrix) {B : ℝ}, 0 ≤ B → OnBoxes N H K V U F (Real.sqrt (H*K*V*U) * B) →
      ‖rectangularEdge q κ N H K V U T a d e F‖ ≤
        C * (T^2*K*U/(H*V))^a * (H*K/q)^(-σ) * (V*U/q)^(-ρ) * B *
          (divisorPrice σ d * divisorPrice ρ e) := by
  obtain ⟨D,c,g⟩ := transfer (ι:=Quad) hk ha an sp rp
  have n : 0 ≤ loss a σ ρ := by unfold loss columnFactor;positivity
  refine ⟨D*loss a σ ρ,by positivity,?_⟩
  intro q _ N d e dp ep H K V U T hp kp vp up tp F B bp h
  have pos := mul_nonneg (Real.sqrt_nonneg (H*K*V*U)) bp
  have test := raw_power_test hp kp vp up pos h ha sp rp
  apply (g q dp ep hp kp vp up tp (rawGrid N) transpose _ (raw_positive N)
    (mul_nonneg pos n) test).trans_eq
  rw [←charges q dp ep hp kp vp up tp]
  ring

end YoungWu.Band
end

-- RSMask
section
open Finset
open private YoungWu.double_inv from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part039AnnularDistinctCross
namespace YoungWu.Band
noncomputable section

def primitiveF (p : ℕ) [Fact p.Prime] (κ : ℕ) : Matrix :=
  fun k v h u => if h.Coprime k ∧ u.Coprime v then rawF p κ k v h u else 0

namespace Primitive

def scaled (I : HurwitzCrossBox) (d e : ℕ) : HurwitzCrossBox :=
  ⟨I.a/d,I.b/d,I.A/e,I.B/e,I.x/d,I.X/d,I.y/e,I.Y/e⟩

def factor (p d e : ℕ) [Fact p.Prime] : ℂ :=
  if (d:ZMod p)*(e:ZMod p) = 0 then 0 else (ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)

theorem factor_bound (p d e : ℕ) [Fact p.Prime] : ‖factor p d e‖ ≤ 1 := by
  have m (a : ℕ) : ‖(ArithmeticFunction.moebius a:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=a)
  rw [factor]
  split
  · simp
  · rw [norm_mul];exact mul_le_one₀ (m d) (norm_nonneg _) (m e)

theorem raw_scale (p : ℕ) [Fact p.Prime] (κ d e k v h u : ℕ) :
    (ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*
      rawF p κ (d*k) (e*v) (d*h) (e*u) =
      factor p d e * rawF p κ k v h u := by
  let t := (d:ZMod p)*(e:ZMod p)
  have l : (((d*h:ℕ):ZMod p))*((e*v:ℕ):ZMod p) = t*((h:ZMod p)*(v:ZMod p)) := by
    simp only [Nat.cast_mul,t];ring
  have r : (((d*k:ℕ):ZMod p))*((e*u:ℕ):ZMod p) = t*((k:ZMod p)*(u:ZMod p)) := by
    simp only [Nat.cast_mul,t];ring
  rw [rawF,l,r,factor]
  by_cases z : t = 0
  · rw [ite_eq_left (show (d:ZMod p)*(e:ZMod p) = 0 from z),z]
    simp [primeParityKernel]
  rw [ite_eq_right (show ¬(d:ZMod p)*(e:ZMod p) = 0 from z),rawF]
  have eq (x y : ZMod p) : t*x=t*y ↔ x=y := mul_right_inj' z
  simp only [primeParityKernel,mul_eq_zero,or_iff_right z,← mul_neg,eq]

theorem reorder (I : HurwitzCrossBox) (F : Matrix) :
    I.value F =
      ∑ k ∈ Ioc I.a I.b, ∑ h ∈ Ioc I.x I.X,
        ∑ u ∈ Ioc I.y I.Y, ∑ v ∈ Ioc I.A I.B, F k v h u := by
  unfold HurwitzCrossBox.value
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [sum_comm]

theorem expand (I : HurwitzCrossBox) (p : ℕ) [Fact p.Prime] (κ : ℕ) :
    I.value (primitiveF p κ) =
      ∑ d ∈ Icc 1 I.b, ∑ e ∈ Icc 1 I.Y,
        factor p d e * (scaled I d e).value (rawF p κ) := by
  have h : I.value (primitiveF p κ) =
      ∑ k ∈ Ioc I.a I.b, ∑ h ∈ (Ioc I.x I.X).filter (fun h => h.Coprime k),
        ∑ u ∈ Ioc I.y I.Y, ∑ v ∈ (Ioc I.A I.B).filter (fun v => v.Coprime u),
          rawF p κ k v h u := by
    rw [reorder]
    simp_rw [sum_filter]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro h _
    by_cases b : h.Coprime k
    · rw [ite_eq_left b]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      rw [primitiveF]
      by_cases w : v.Coprime u
      · rw [ite_eq_left (show h.Coprime k ∧ u.Coprime v from ⟨b,w.symm⟩),ite_eq_left w]
      · rw [ite_eq_right (show ¬(h.Coprime k ∧ u.Coprime v) from fun q => w q.2.symm),
          ite_eq_right w]
    · simp [primitiveF,b]
  rw [h,YoungWu.double_inv I.a I.b (fun _ => I.x) I.X I.y I.Y
    (fun _ => I.A) I.B (fun k h u v => rawF p κ k v h u)]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  rw [reorder]
  simp only [scaled,mul_sum,raw_scale]

end Primitive
end
end YoungWu.Band

open Finset Real
namespace YoungWu.Band.Primitive
open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

variable {p N : ℕ} [Fact p.Prime] {τ H K V U : ℝ} {I : HurwitzCrossBox}

def Upper (p κ : ℕ) [Fact p.Prime] (τ D : ℝ) : Prop :=
  ∀ {H K V U : ℝ}, 1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
    H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) →
    ∀ J : HurwitzCrossBox, J.x ≤ J.X → J.A ≤ J.B →
    (J.X:ℝ) ≤ 2*H → (J.b:ℝ) ≤ 2*K → (J.B:ℝ) ≤ 2*V → (J.Y:ℝ) ≤ 2*U →
    ‖J.value (rawF p κ)‖ ≤ √(H*K*V*U)*(D/upperBandMode p H K V U)

theorem plain_mode (p : ℕ) [Fact p.Prime] (kp : 0 < K) (up : 0 < U)
    (a : K*U*(p:ℝ)^(6/7:ℝ) ≤ H*V) :
    upperBandMode p H K V U = 1 := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [upperBandMode,min_eq_left]
  rw [le_div_iff₀ (by positivity),one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [← Real.rpow_mul_natCast pp.le,show (3/7:ℝ)*(2:ℕ) = 6/7 by norm_num,
    le_div_iff₀ (by positivity),mul_comm]
  exact a

theorem scaled_empty {d e : ℕ} (f : Matrix)
    (h : I.X/d = 0 ∨ I.b/d = 0 ∨ I.B/e = 0 ∨ I.Y/e = 0) :
    (scaled I d e).value f = 0 := by
  have z (m : ℕ) : Ioc m 0 = (∅:Finset ℕ) := by ext i;simp <;> omega
  rcases h with h|h|h|h <;> simp [scaled,HurwitzCrossBox.value,h,z]

theorem quotient_scale {n d : ℕ} (dp : 0 < d)
    (nd : n/d ≠ 0) (h : (n:ℝ) ≤ 2*H) :
    1/2 ≤ H/d ∧ (↑(n/d:ℕ):ℝ) ≤ 2*(H/d) := by
  have l : 1 ≤ ((n/d:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nd
  have r : ((n/d:ℕ):ℝ) ≤ 2*(H/d) := by
    rw [← mul_div_assoc]
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right h (by positivity))
  exact ⟨by linarith,r⟩

theorem cap_shrink {d : ℕ} (dp : 0 < d) (hp : 1/2 ≤ H) (kp : 1/2 ≤ K)
    (a : H*K ≤ (p:ℝ)^(1+τ)) : H/d * (K/d) ≤ (p:ℝ)^(1+τ) := by
  have o : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have h : 0 ≤ H := by linarith
  have k : 0 ≤ K := by linarith
  exact (mul_le_mul (div_le_self h o) (div_le_self k o) (by positivity) h).trans a

theorem scale_amplitude {d e D : ℝ} (dp : 0 < d) (ep : 0 < e)
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U) :
    √(H/d*(K/d)*(V/e)*(U/e))*D =
      √(H*K*V*U)*D*d⁻¹*e⁻¹ := by
  rw [show H/d*(K/d)*(V/e)*(U/e)=H*K*V*U/(d*e)^2 by field_simp,
    Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

set_option maxHeartbeats 600000 in
theorem scaled_estimate {κ : ℕ} {D : ℝ} (hd : 0 ≤ D) (h : Upper p κ τ D)
    (hp : 1/2 ≤ H) (kp : 1/2 ≤ K) (vp : 1/2 ≤ V) (up : 1/2 ≤ U)
    (a : H*K ≤ (p:ℝ)^(1+τ)) (b : V*U ≤ (p:ℝ)^(1+τ))
    (c : K*U*(p:ℝ)^(6/7:ℝ) ≤ H*V) (hi : I.Support N H K V U)
    {d e : ℕ} (dp : 0 < d) (ep : 0 < e) :
    ‖factor p d e * (scaled I d e).value (rawF p κ)‖ ≤
      √(H*K*V*U)*D*(d:ℝ)⁻¹*(e:ℝ)⁻¹ := by
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (factor_bound ..)).trans
  by_cases empty : I.X/d = 0 ∨ I.b/d = 0 ∨ I.B/e = 0 ∨ I.Y/e = 0
  · rw [scaled_empty _ empty,norm_zero]
    positivity
  push Not at empty
  obtain ⟨l,hl⟩ := quotient_scale dp empty.1 hi.XH
  obtain ⟨m,hm⟩ := quotient_scale dp empty.2.1 hi.bK
  obtain ⟨n,hn⟩ := quotient_scale ep empty.2.2.1 hi.BV
  obtain ⟨q,hq⟩ := quotient_scale ep empty.2.2.2 hi.YU
  have r : K/d*(U/e)*(p:ℝ)^(6/7:ℝ) ≤ H/d*(V/e) := by
    convert div_le_div_of_nonneg_right c (show 0 ≤ (d:ℝ)*e by positivity) using 1 <;> ring
  have s := h l m n q (cap_shrink dp hp kp a) (cap_shrink ep vp up b)
    (scaled I d e) (Nat.div_le_div_right hi.xx.le) (Nat.div_le_div_right hi.AB.le)
    hl hm hn hq
  rw [plain_mode p (by linarith) (by linarith) r,div_one] at s
  exact s.trans_eq (scale_amplitude (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith) (by linarith))

theorem harmonic_window {m : ℕ} (pp : 0 < p) (mp : 0 < m)
    (ltau : τ ≤ 1/100) (k : 1/2 ≤ H) (a : H*K ≤ (p:ℝ)^(1+τ))
    (hc : (m:ℝ) ≤ 2*K) :
    (∑ i ∈ Icc 1 m, (i:ℝ)⁻¹) ≤ 5*(1+log p) := by
  have p0 : 0 < (p:ℝ) := by positivity
  have pn := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast pp)
  have b : (m:ℝ) ≤ 4*(p:ℝ)^(1+τ) := by
    nlinarith [show 0 ≤ (m:ℝ) by positivity,show 0 ≤ K by linarith [Nat.cast_nonneg (α:=ℝ) m]]
  have r := Real.log_le_log (by positivity) b
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow p0] at r
  apply (harmonic_sum_bound m).trans
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num),
    mul_le_mul_of_nonneg_right ltau pn]

theorem lift_estimate {κ : ℕ} {D : ℝ} (hd : 0 ≤ D) (h : Upper p κ τ D)
    (ltau : τ ≤ 1/100) (hp : 1/2 ≤ H) (kp : 1/2 ≤ K) (vp : 1/2 ≤ V) (up : 1/2 ≤ U)
    (a : H*K ≤ (p:ℝ)^(1+τ)) (b : V*U ≤ (p:ℝ)^(1+τ))
    (c : K*U*(p:ℝ)^(6/7:ℝ) ≤ H*V) (N : ℕ) :
    OnBoxes N H K V U (primitiveF p κ) (√(H*K*V*U)*D*(5*(1+log p))^2) := by
  intro I hi
  have pp := (Fact.out : p.Prime).pos
  have pn := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast pp)
  have m := harmonic_window pp (Nat.zero_lt_of_lt hi.ab) ltau hp a hi.bK
  have n := harmonic_window pp (Nat.zero_lt_of_lt hi.yy) ltau vp b hi.YU
  rw [expand]
  have row (d : ℕ) (h1 : d∈Icc 1 I.b) :=
    (norm_sum_le ..).trans (sum_le_sum fun e (h2 : e ∈ Icc 1 I.Y) =>
      scaled_estimate hd h hp kp vp up a b c hi (mem_Icc.mp h1).1 (mem_Icc.mp h2).1)
  apply ((norm_sum_le ..).trans (sum_le_sum row)).trans
  simp only [← mul_sum,← sum_mul]
  rw [mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul m n
    (sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)

end YoungWu.Band.Primitive
end

-- CrossSmooth
section
open Real Finset
open scoped Classical
namespace YoungWu

set_option maxHeartbeats 650000 in
theorem hurwitz_cross_smooth_unity {p n:ℕ} (hn:n∈Ioc 0 (p-1)):
    (∑i∈range (hurwitzCrossSmoothDepth p),
      (hurwitzOrbitWindow (n/hurwitzCrossSmoothScale i):ℂ))=1:=by
  obtain ⟨np,nb⟩:=mem_Ioc.mp hn
  have pp:0<p:=by omega
  have p1:1≤(n:ℝ):=by exact_mod_cast np
  have p2:p≤p^2:=by rw [sq];exact Nat.le_mul_of_pos_right _ pp
  have mass:(n:ℝ)≤(2:ℝ)^hurwitzModularDepth p:=by
    have cap:p^2<2^hurwitzModularDepth p:=Nat.lt_pow_succ_log_self (by decide:1<2) _
    exact_mod_cast le_trans (show n≤p^2 by omega) cap.le
  have lo:5/4≤(n:ℝ)/(1/2):=by linarith
  have hi:(n:ℝ)/(1/2)/(6/5)^hurwitzCrossSmoothDepth p≤9/8:=by
    apply le_trans _ (by norm_num: (1:ℝ)≤9/8)
    rw [div_le_one (by positivity),hurwitzCrossSmoothDepth,pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (show 0≤(2:ℝ) by norm_num)
      (show (2:ℝ)≤(6/5)^4 by norm_num) (hurwitzModularDepth p+1))
    rw [pow_succ];linarith
  rw [←Complex.ofReal_sum,←Complex.ofReal_one]
  simp only [hurwitzCrossSmoothScale,←div_div]
  exact congrArg Complex.ofReal (hurwitz_orbit_partition _ _ lo hi)

set_option maxHeartbeats 650000 in
private theorem distribute (T:Finset ℕ) (h k l j:ℕ→ℂ) (x:ℂ):
    (∑i∈T×ˢT×ˢT×ˢT,h i.1*k i.2.1*l i.2.2.1*j i.2.2.2*x)=
      (∑i∈T,h i)*(∑i∈T,k i)*(∑i∈T,l i)*(∑i∈T,j i)*x:=by
  simp only [sum_product,←sum_mul,←mul_sum]

set_option maxHeartbeats 650000 in
theorem hurwitz_cross_smooth_partition (p:ℕ) (f:ℕ→ℕ→ℕ→ℕ→ℂ):
    (HurwitzCrossBox.whole p).value f=
      ∑i∈hurwitzCrossSmoothIndices p,
        hurwitzCrossWindowSum p (hurwitzCrossSmoothScale i.1) (hurwitzCrossSmoothScale i.2.1)
          (hurwitzCrossSmoothScale i.2.2.1) (hurwitzCrossSmoothScale i.2.2.2) f:=by
  simp only [hurwitzCrossWindowSum,HurwitzCrossBox.whole,HurwitzCrossBox.value]
  simp_rw [sum_comm (s:=hurwitzCrossSmoothIndices p) (t:=Ioc 0 (p-1))]
  apply sum_congr rfl;intro k hk
  apply sum_congr rfl;intro l hl
  apply sum_congr rfl;intro h hh
  apply sum_congr rfl;intro j hj
  let W (a n:ℕ):ℂ:=hurwitzOrbitWindow (a/hurwitzCrossSmoothScale n)
  unfold hurwitzCrossSmoothIndices
  rw [distribute _ (W h) (W k) (W l) (W j)]
  simp only [W,hurwitz_cross_smooth_unity hh,hurwitz_cross_smooth_unity hk,
    hurwitz_cross_smooth_unity hl,hurwitz_cross_smooth_unity hj,one_mul]

set_option maxHeartbeats 650000 in
theorem hurwitz_cross_smooth_card {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ},0<p→((hurwitzCrossSmoothIndices p).card:ℝ)≤C*(p:ℝ)^ε:=by
  obtain ⟨D,d0,f⟩:=HurwitzCrossBox.cardinal ep
  refine ⟨4^4*D,by positivity,?_⟩
  intro p pp
  have e:((hurwitzCrossSmoothIndices p).card:ℝ)=
      4^4*((HurwitzCrossBox.indices p).card:ℝ):=by
    simp only [hurwitzCrossSmoothIndices,hurwitzCrossSmoothDepth,HurwitzCrossBox.indices,
      HurwitzCrossBox.levels,card_product,card_range,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [e,mul_assoc]
  exact mul_le_mul_of_nonneg_left (f pp) (by positivity)

end YoungWu
end

-- RSTail
section
open Finset
namespace YoungWu.Band
noncomputable section

def fourCut (H K V U : ℝ) (v : Quad) : ℂ :=
  ((hurwitzOrbitWindow ((v.1.1:ℝ)/H):ℂ) * (hurwitzOrbitWindow ((v.1.2:ℝ)/K):ℂ)) *
  ((hurwitzOrbitWindow ((v.2.1:ℝ)/V):ℂ) * (hurwitzOrbitWindow ((v.2.2:ℝ)/U):ℂ))

def cutTotal (H K V U : ℝ) (f : Quad → ℂ) : ℂ :=
  ∑' v, fourCut H K V U v * f v

def cutAt (i : HurwitzCrossIndex) (f : Quad → ℂ) : ℂ :=
  cutTotal (hurwitzCrossSmoothScale i.1) (hurwitzCrossSmoothScale i.2.1)
    (hurwitzCrossSmoothScale i.2.2.1) (hurwitzCrossSmoothScale i.2.2.2) f

def sumCut (p : ℕ) (f : Quad → ℂ) : ℂ :=
  ∑ i ∈ hurwitzCrossSmoothIndices p, cutAt i f

theorem axis_mem {H : ℝ} {n N : ℕ} (h : 0 < H) (b : 2*H < N)
    (w : (hurwitzOrbitWindow ((n:ℝ)/H):ℂ) ≠ 0) : n ∈ Ioc 0 (N-1) := by
  obtain ⟨l,r⟩ := hurwitz_orbit_window_support (Complex.ofReal_ne_zero.mp w)
  have x := (lt_div_iff₀ h).mp l
  have y := (div_lt_iff₀ h).mp r
  have a : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have c : n < N := by exact_mod_cast (show (n:ℝ) < N by linarith)
  exact mem_Ioc.mpr ⟨a,by omega⟩

theorem cutTotal_finite {H K V U : ℝ} {N : ℕ}
    (H0 : 0 < H) (K0 : 0 < K) (V0 : 0 < V) (U0 : 0 < U)
    (h : 2*H < N) (k : 2*K < N) (v : 2*V < N) (u : 2*U < N) (f : Quad → ℂ) :
    cutTotal H K V U f =
      ∑ t ∈ ((Ioc 0 (N-1)) ×ˢ Ioc 0 (N-1)) ×ˢ ((Ioc 0 (N-1)) ×ˢ Ioc 0 (N-1)),
        fourCut H K V U t * f t := by
  apply tsum_eq_sum
  intro t ht
  by_contra q
  have a := (mul_ne_zero_iff.mp q).1
  rw [fourCut] at a
  obtain ⟨b,c⟩ := mul_ne_zero_iff.mp a
  obtain ⟨d,e⟩ := mul_ne_zero_iff.mp b
  obtain ⟨g,j⟩ := mul_ne_zero_iff.mp c
  exact ht (mem_product.mpr ⟨mem_product.mpr ⟨axis_mem H0 h d,axis_mem K0 k e⟩,
    mem_product.mpr ⟨axis_mem V0 v g,axis_mem U0 u j⟩⟩)

theorem fourCut_bound (H K V U : ℝ) (v : Quad) : ‖fourCut H K V U v‖ ≤ 1 := by
  have s (x : ℝ) : ‖(hurwitzOrbitWindow x:ℂ)‖ ≤ 1 := by
    obtain ⟨l,r⟩ := hurwitz_orbit_window_bounds x
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l]
  simp only [fourCut,norm_mul]
  exact mul_le_one₀ (mul_le_one₀ (s _) (norm_nonneg _) (s _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_le_one₀ (s _) (norm_nonneg _) (s _))

theorem cut_sum (H K V U : ℝ) {f : Quad → ℂ} (hf : Summable f) :
    HasSum (fun v => fourCut H K V U v * f v) (cutTotal H K V U f) := by
  apply Summable.hasSum
  apply hf.norm.of_norm_bounded
  intro v
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (fourCut_bound ..)

def axisSum (p n : ℕ) : ℝ :=
  ∑ i ∈ range (hurwitzCrossSmoothDepth p),
    hurwitzOrbitWindow ((n:ℝ)/hurwitzCrossSmoothScale i)

def coverSum (p : ℕ) (v : Quad) : ℝ :=
  (axisSum p v.1.1 * axisSum p v.1.2) * (axisSum p v.2.1 * axisSum p v.2.2)

theorem axis_bounds (p n : ℕ) : 0 ≤ axisSum p n ∧ axisSum p n ≤ 1 := by
  constructor
  · exact sum_nonneg fun _ _ => (hurwitz_orbit_window_bounds _).1
  · simp only [axisSum,hurwitzCrossSmoothScale,← div_div,hurwitz_orbit_window_sum]
    exact (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)

theorem cover_bounds (p : ℕ) (v : Quad) : 0 ≤ coverSum p v ∧ coverSum p v ≤ 1 := by
  have b (i j : ℕ) : 0 ≤ axisSum p i * axisSum p j ∧ axisSum p i * axisSum p j ≤ 1 :=
    ⟨mul_nonneg (axis_bounds ..).1 (axis_bounds ..).1,
      mul_le_one₀ (axis_bounds ..).2 (axis_bounds ..).1 (axis_bounds ..).2⟩
  exact ⟨mul_nonneg (b ..).1 (b ..).1,mul_le_one₀ (b ..).2 (b ..).1 (b ..).2⟩

theorem axis_full {p n : ℕ} (hn : 0 < n) (h : n ≤ p^2) : axisSum p n = 1 := by
  have p1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have mass : (n:ℝ) ≤ (2:ℝ)^hurwitzModularDepth p := by
    have cap : p^2 < 2^hurwitzModularDepth p := Nat.lt_pow_succ_log_self (by decide : 1<2) _
    exact_mod_cast h.trans cap.le
  have lo : 5/4 ≤ (n:ℝ)/(1/2) := by linarith
  have hi : (n:ℝ)/(1/2)/(6/5)^hurwitzCrossSmoothDepth p ≤ 9/8 := by
    apply le_trans _ (by norm_num : (1:ℝ) ≤ 9/8)
    rw [div_le_one (by positivity),hurwitzCrossSmoothDepth,pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (show 0≤(2:ℝ) by norm_num)
      (show (2:ℝ) ≤ (6/5)^4 by norm_num) (hurwitzModularDepth p+1))
    rw [pow_succ];linarith
  simp only [axisSum,hurwitzCrossSmoothScale,← div_div]
  exact hurwitz_orbit_partition _ _ lo hi

def inside (p : ℕ) (v : Quad) : Prop :=
  (v.1.1 ≤ p^2 ∧ v.1.2 ≤ p^2) ∧ (v.2.1 ≤ p^2 ∧ v.2.2 ≤ p^2)

theorem cover_full {p : ℕ} {v : Quad}
    (hz : (0 < v.1.1 ∧ 0 < v.1.2) ∧ (0 < v.2.1 ∧ 0 < v.2.2))
    (hi : inside p v) : coverSum p v = 1 := by
  rw [coverSum,axis_full hz.1.1 hi.1.1,axis_full hz.1.2 hi.1.2,
    axis_full hz.2.1 hi.2.1,axis_full hz.2.2 hi.2.2,one_mul,one_mul]

theorem sumCut_series (p : ℕ) {f : Quad → ℂ} (hf : Summable f) :
    HasSum (fun v => (coverSum p v:ℂ) * f v) (sumCut p f) := by
  have h (i : HurwitzCrossIndex) (_ : i ∈ hurwitzCrossSmoothIndices p) :=
    cut_sum (hurwitzCrossSmoothScale i.1) (hurwitzCrossSmoothScale i.2.1)
      (hurwitzCrossSmoothScale i.2.2.1) (hurwitzCrossSmoothScale i.2.2.2) hf
  apply (hasSum_sum h).congr_fun
  intro v
  simp only [hurwitzCrossSmoothIndices,fourCut,coverSum,axisSum,Complex.ofReal_mul,
    Complex.ofReal_sum,sum_product,← sum_mul,← mul_sum]

end
end YoungWu.Band
end

-- CrossSliceClip
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu.HurwitzCrossBox
variable (I:HurwitzCrossBox)

def clip:HurwitzCrossBox:=⟨I.a,min I.b I.X,I.A,I.B,I.x,I.X,I.y,min I.Y I.B⟩

theorem clipped {p:ℕ} (pp:0<p) (s w z:Bool):
    I.clip.actual p s w z=I.actual p s w z ∧
    I.clip.model p s w z=I.model p s w z:=by
  have g {F:ℕ→ℕ→ℕ→ℕ→ℝ} (e:∀k l r t,r<k ∨ l<t → F k l r t=0):
      I.clip.weighted p w z F=I.weighted p w z F:=by
    simp only [weighted,value,clip]
    apply sum_subset (Ioc_subset_Ioc_right (min_le_left ..)) ?_ |>.trans
    · apply sum_congr rfl;intro k _
      apply sum_congr rfl;intro l hl
      apply sum_congr rfl;intro r _
      apply sum_subset (Ioc_subset_Ioc_right (min_le_left ..))
      intro t ht hn
      have lt:l<t:=by
        simp only [mem_Ioc] at ht hn hl;omega
      rw [e k l r t (.inr lt),Complex.ofReal_zero,mul_zero]
    · intro k hk hn
      apply sum_eq_zero;intro l _
      apply sum_eq_zero;intro r hr
      apply sum_eq_zero;intro t _
      have rk:r<k:=by
        simp only [mem_Ioc] at hk hn hr;omega
      rw [e k l r t (.inl rk),Complex.ofReal_zero,mul_zero]
  constructor
  · apply g
    intro k l r t u
    exact ite_eq_right (by omega)
  apply g
  intro k l r t u
  apply hurwitz_cross_gap_zero (Nat.cast_pos.mpr pp) s (p^3)
    (Nat.cast_nonneg (k-1)) (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg (l-1)) (Nat.cast_le.mpr (Nat.sub_le ..))
    (Nat.cast_nonneg (r-1)) (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg (t-1)) (Nat.cast_le.mpr (Nat.sub_le ..))
  exact_mod_cast (show r≤k-1 ∨ l≤t-1 by omega)

namespace Support
variable {I} {p:ℕ} {H K V U:ℝ} (v:I.Support p H K V U)
include v

theorem cut (e:¬(I.X≤I.a ∨ I.B≤I.y)):
    I.clip.Valid p ∧ I.clip.Support p H K V U:=by
  obtain ⟨ab,AB,xx,yy,da,dA,dx,dy,bp,Bp,xp,yp,Ka,VA,Hx,Uy,bK,BV,XH,YU,ta,tA,tx,ty⟩:=v
  simp only [clip]
  have l:I.a < min I.b I.X:=by omega
  have r:I.y < min I.Y I.B:=by omega
  have ld:min I.b I.X≤2*(I.a+1):=by omega
  have rd:min I.Y I.B≤2*(I.y+1):=by omega
  refine ⟨⟨l,AB,xx,r,ld,dA,dx,rd,min_le_right ..,min_le_right ..,xp,Bp⟩,
    l,AB,xx,r,ld,dA,dx,rd,by dsimp;omega,Bp,xp,by dsimp;omega,Ka,VA,Hx,Uy,
    (Nat.cast_le.mpr (min_le_left ..)).trans bK,BV,XH,(Nat.cast_le.mpr (min_le_left ..)).trans YU,
    fun h=>(min_le_left ..).trans (ta h),tA,tx,fun h=>(min_le_left ..).trans (ty h)⟩

theorem flipped:I.swap.Support p V U H K:=
  ⟨v.yy,v.xx,v.AB,v.ab,v.dy,v.dx,v.dA,v.da,v.yp,v.xp,v.Bp,v.bp,v.Uy,v.Hx,v.VA,v.Ka,
   v.YU,v.XH,v.BV,v.bK,v.ty,v.tx,v.tA,v.ta⟩

theorem lower:K≤I.b ∧ V≤I.B ∧ H≤I.X ∧ U≤I.Y:=
  ⟨v.Ka.le.trans (Nat.cast_le.mpr v.ab),v.VA.le.trans (Nat.cast_le.mpr v.AB),
   v.Hx.le.trans (Nat.cast_le.mpr v.xx),v.Uy.le.trans (Nat.cast_le.mpr v.yy)⟩

theorem first (h:2*K≤H):I.b≤I.x:=by
  have a:(I.b:ℝ)<((I.x+1:ℕ):ℝ):=v.bK.trans_lt (h.trans_lt v.Hx)
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp a)

theorem separated (l:2*K≤H) (r:2*U≤V):I.Separated p:=by
  have t:=v.first l
  have u:I.Y≤I.A:=v.flipped.first r
  exact ⟨⟨v.ab,v.AB,v.xx,v.yy,v.da,v.dA,v.dx,v.dy,t.trans v.xx.le,u.trans v.AB.le,v.xp,v.Bp⟩,
    t,u,v.tx ((Nat.zero_lt_of_lt v.ab).trans_le t),v.tA ((Nat.zero_lt_of_lt v.yy).trans_le u)⟩

end Support

end YoungWu.HurwitzCrossBox
end

-- CrossWide
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private rays ray_total signed_mass from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
open private physical_difference from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut

set_option maxHeartbeats 800000 in
private theorem cross_wide_diff {p a b A B x X y Y:ℕ} [Fact p.Prime] (p3:3≤p)
    (xp:X<p) (Bp:B<p) (bx:b≤x) (YA:Y≤A) (w z:Bool):
    (∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,
      hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
        (hurwitzCrossPoint p (w.xor z) k l h j:ℂ))-
    (∑k∈Ioc a b,∑j∈Ioc y Y,hurwitzOppositeSignedWindow p k j x X A B w z)=
    ((hurwitzHyperbolaDensity p:ℂ)-1/(p:ℂ))*
      ((∑i∈rays x X a b,hurwitzMellinAreaWeight p w (i.2*i.1))*
        (∑i∈rays A B y Y,conj (hurwitzMellinAreaWeight p z (i.2*i.1)))):=by
  rw [←ray_total x X a b (fun k h=>hurwitzMellinAreaWeight p w (h*k)),
    ←ray_total A B y Y (fun j l=>conj (hurwitzMellinAreaWeight p z (l*j)))]
  simp_rw [sum_comm (s:=Ioc A B) (t:=Ioc x X),sum_comm (s:=Ioc A B) (t:=Ioc y Y)]
  simp only [hurwitzOppositeSignedWindow]
  simp_rw [sum_comm (s:=Ioc y Y) (t:=(Ioc x X).filter _)]
  rw [←sum_sub_distrib,sum_mul,mul_sum]
  apply sum_congr rfl;intro k hk
  rw [sum_filter,sum_filter,sum_mul,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro h hh
  have kh:=lt_of_le_of_lt ((mem_Ioc.mp hk).2.trans bx) (mem_Ioc.mp hh).1
  by_cases hc:h.Coprime k
  · rw [ite_eq_left hc,ite_eq_left hc,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro j hj
    rw [sum_filter,sum_filter,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro l hl
    have jl:=lt_of_le_of_lt ((mem_Ioc.mp hj).2.trans YA) (mem_Ioc.mp hl).1
    by_cases lc:l.Coprime j
    · have jp:=Nat.zero_lt_of_lt (mem_Ioc.mp hj).1
      have lp:=(mem_Ioc.mp hl).2.trans_lt Bp
      have eq:=hurwitz_cross_point_residue p3 kh jl jp
        (Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_of_lt kh) ((mem_Ioc.mp hh).2.trans_lt xp))
        (Nat.not_dvd_of_pos_of_lt (jp.trans jl) lp) (Nat.not_dvd_of_pos_of_lt jp (jl.trans lp))
        hc lc.symm w z
      have ne:(h,k)≠(j,l):=by simp only [ne_eq,Prod.mk.injEq];omega
      have ray (m n:ℕ) (s:Bool):
          hurwitzMellinSignedRayWeight p ((m,n),s)=hurwitzMellinAreaWeight p s (m*n):=rfl
      simp only [eq,and_iff_right ne,ite_eq_left lc,ray,Nat.mul_comm l j]
      split <;> push_cast <;> ring
    · simp [hurwitzCrossPoint,kh,jl,lc,show ¬j.Coprime l from fun u=>lc u.symm]
  · simp [hurwitzCrossPoint,hc]

private theorem cross_wide_prices {p:ℕ} [Fact p.Prime]:
    ‖(hurwitzHyperbolaDensity p:ℂ)-1/(p:ℂ)‖≤
      ‖((p:ℂ)-1)⁻¹-(hurwitzHyperbolaDensity p:ℂ)‖:=by
  have hp:=(Fact.out:p.Prime)
  have pr:2≤(p:ℝ):=by exact_mod_cast hp.two_le
  have pp:0<(p:ℝ):=by linarith
  have a:hurwitzHyperbolaDensity p≤1/(p:ℝ):=by
    unfold hurwitzHyperbolaDensity
    rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,sq,←div_div]
    exact div_le_div_of_nonneg_right ((div_le_one pp).mpr (by linarith)) pp.le
  have b:1/(p:ℝ)≤((p:ℝ)-1)⁻¹:=by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have u:(hurwitzHyperbolaDensity p:ℂ)-1/(p:ℂ)=((hurwitzHyperbolaDensity p-1/(p:ℝ):ℝ):ℂ):=by
    push_cast;rfl
  have v:((p:ℂ)-1)⁻¹-(hurwitzHyperbolaDensity p:ℂ)=((((p:ℝ)-1)⁻¹-hurwitzHyperbolaDensity p:ℝ):ℂ):=by
    push_cast;rfl
  rw [u,v,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr a),abs_of_nonneg (sub_nonneg.mpr (a.trans b))]
  linarith

set_option maxHeartbeats 800000 in

theorem hurwitz_cross_wide_area {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p a b A B x X y Y:ℕ) [Fact p.Prime],16≤p →
    0<x → x≤X → X≤2*x → X<p → 0<A → A≤B → B≤2*A → B<p →
    b≤x → b≤2*(a+1) → Y≤A → Y≤2*(y+1) →
    ∀{W:ℝ},1≤W → (b:ℝ)*X*Y*B≤(W*p)^2 →
    ((b:ℝ)*Y*(p:ℝ)^(6/7:ℝ)≤(x:ℝ)*A ∨ (b:ℝ)*X*Y*B≤((p:ℝ)^(1-1/14:ℝ))^2) →
    ∀w z:Bool,‖∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,
      hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
        (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)‖≤C*W*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨D,d0,cover⟩:=hurwitz_orbit_inverse_cover ep
  obtain ⟨H,h0,small⟩:=hurwitz_reciprocity_gain_physical ep
  obtain ⟨E,e0,err⟩:=hurwitz_fkm_change_density ep
  obtain ⟨G,g0,finite⟩:=physical_difference
  refine ⟨E+G+(D+H),by positivity,?_⟩
  intro p a b A B x X y Y _ p16 px xx dx xp pA AB dA Bp bx db YA dY W w1 cap axis w z
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have wp:=zero_lt_one.trans_le w1
  have bp:=bx.trans_lt (xx.trans_lt xp)
  have Yp:=YA.trans_lt (AB.trans_lt Bp)
  have vol:(sqrt (b:ℝ)*sqrt (X:ℝ))*(sqrt (Y:ℝ)*sqrt (B:ℝ))≤W*p:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),
      sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),←mul_assoc]
    exact cap
  let S:=∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,
      hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
        (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)
  let T:=∑k∈Ioc a b,∑j∈Ioc y Y,hurwitzOppositeSignedWindow p k j x X A B w z
  let F:=hurwitzFkmPrimitiveCell (hurwitzFkmPhase p (w.xor z)) w z x X A B a b y Y
  let P:=hurwitzReciprocityGainPhysical p x X A B a b y Y w z
  have changePrice:‖S-T‖≤‖T-F‖:=by
    dsimp only [S,T,F]
    rw [cross_wide_diff (by omega) xp Bp bx YA w z,signed_mass x X A B a b y Y w z xp Yp,
      norm_mul,norm_mul (((p:ℂ)-1)⁻¹-(hurwitzHyperbolaDensity p:ℂ))]
    exact mul_le_mul_of_nonneg_right (cross_wide_prices (p:=p)) (norm_nonneg _)
  have s:‖S-T‖≤E*W*(p:ℝ)^(-(1/14)+ε:ℝ):=by
    apply (changePrice.trans (err p x X A B a b y Y xp Yp wp.le vol w z)).trans
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1 (by linarith)) (by positivity)
  have t:‖T-P‖≤G*W*(p:ℝ)^(-(1/14)+ε:ℝ):=by
    rw [norm_sub_rev]
    apply (finite p x X A B a b y Y xp bp Bp Yp w z).trans
    exact mul_le_mul (le_mul_of_one_le_right g0 w1) (rpow_le_rpow_of_exponent_le p1 (by linarith))
      (by positivity) (by positivity)
  have r:‖P‖≤(D+H)*W*(p:ℝ)^(-(1/14)+ε:ℝ):=by
    rcases axis with axis|axis
    · apply (cover p x X A B a b y Y p16 px xx dx xp pA AB dA Bp bx db YA dY w1 cap axis w z).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h0)
        wp.le) (by positivity)
    · have hc:HurwitzReciprocityGainPhysicalCell p x X A B a b y Y W (1/14):=
        ⟨⟨px,xx,dx,xp⟩,⟨pA,AB,dA,Bp⟩,⟨bx,db⟩,⟨YA,dY⟩,.inl (.inl axis)⟩
      apply (small p x X A B a b y Y w1 (by norm_num: (0:ℝ)≤1/14) (by norm_num) hc w z).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left d0)
        wp.le) (by positivity)
  have total:‖S‖≤‖S-T‖+‖T-P‖+‖P‖:=by
    have n:=(norm_add_le ((S-T)+(T-P)) P).trans (add_le_add_left (norm_add_le (S-T) (T-P)) ‖P‖)
    simpa only [sub_add_sub_cancel,sub_add_cancel] using n
  exact total.trans ((add_le_add (add_le_add s t) r).trans_eq (by ring))

private theorem cross_wide_decay {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀{p k l h j:ℕ},0<p → 0<k → 0<l → 0<h → 0<j →
    (p:ℝ)^ε≤((k:ℝ)*h/p)*((l:ℝ)*j/p) →
    ∀w z:Bool,‖hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
        (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)‖≤C*(p:ℝ)^(-(5:ℝ)):=by
  let N:=1+5/ε
  have n1:1≤N:=le_add_of_nonneg_right (by positivity)
  have np:=zero_lt_one.trans_le n1
  obtain ⟨D,d0,radial⟩:=hurwitz_height_profile_power ((by norm_num: (3:ℝ)/4≤1).trans n1)
  refine ⟨D^2,by positivity,?_⟩
  intro p k l h j pp kp lp hp jp cap w z
  have p1:1≤(p:ℝ):=by exact_mod_cast pp
  have pr:=zero_lt_one.trans_le p1
  have price:‖(hurwitzCrossPoint p (w.xor z) k l h j:ℂ)‖≤1:=by
    have q:1/(p:ℝ)≤1:=(div_le_one pr).mpr p1
    have u:0≤1/(p:ℝ):=by positivity
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le,hurwitzCrossPoint]
    split_ifs <;> constructor <;> linarith
  let U:=(k:ℝ)*h/p
  let V:=(l:ℝ)*j/p
  have up:0<U:=by unfold U;positivity
  have vp:0<V:=by unfold V;positivity
  have eq:=hurwitz_layer_grid_weight pp w z ((k,l),(h,j))
  change (p:ℂ)*(hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l)))=
    hurwitzNormalizedSignedProfile w U*conj (hurwitzNormalizedSignedProfile z V) at eq
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) price).trans
  apply (le_mul_of_one_le_left (norm_nonneg _) p1).trans
  nth_rw 1 [←Complex.norm_natCast]
  rw [←norm_mul,eq,norm_mul,RCLike.norm_conj]
  apply (mul_le_mul (radial w up) (radial z vp) (norm_nonneg _) (by positivity)).trans
  calc
    _ = D^2*(U*V)^(-N):=by rw [mul_rpow up.le vp.le];ring
    _ ≤ D^2*((p:ℝ)^ε)^(-N):=mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) cap (neg_nonpos.mpr np.le)) (by positivity)
    _ ≤ _:=by
      rw [←rpow_mul pr.le]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow_of_exponent_le p1
      dsimp only [N];field_simp;linarith

private theorem cross_wide_aggregate {p a b A B x X y Y:ℕ}
    (bp:b≤p) (Bp:B≤p) (xp:X≤p) (Yp:Y≤p)
    (f:ℕ→ℕ→ℕ→ℕ→ℂ) {D:ℝ} (d0:0≤D)
    (price:∀k∈Ioc a b,∀l∈Ioc A B,∀h∈Ioc x X,∀j∈Ioc y Y,‖f k l h j‖≤D):
    ‖∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,f k l h j‖≤(p:ℝ)^4*D:=by
  have row {s t:ℕ} (tp:t≤p) {g:ℕ→ℂ} {U:ℝ} (up:0≤U)
      (h:∀n∈Ioc s t,‖g n‖≤U):‖∑n∈Ioc s t,g n‖≤(p:ℝ)*U:=by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le ..).trans tp)) up
  rw [show (p:ℝ)^4*D=(p:ℝ)*(p*(p*(p*D))) by ring]
  apply row bp (by positivity);intro k hk
  apply row Bp (by positivity);intro l hl
  apply row xp (by positivity);intro h hh
  exact row Yp d0 (price k hk l hl h hh)

set_option maxHeartbeats 900000 in

theorem hurwitz_cross_wide {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p a b A B x X y Y:ℕ) [Fact p.Prime],16≤p →
    0<x → x≤X → X≤2*x → X<p → 0<A → A≤B → B≤2*A → B<p →
    b≤x → b≤2*(a+1) → Y≤A → Y≤2*(y+1) →
    (b:ℝ)*Y*(p:ℝ)^(6/7:ℝ)≤(x:ℝ)*A →
    ∀w z:Bool,‖∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,
      hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
        (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  have et:0<ε/2:=by positivity
  obtain ⟨D,d0,area⟩:=hurwitz_cross_wide_area et
  obtain ⟨E,e0,decay⟩:=cross_wide_decay ep
  refine ⟨4*D+E,by positivity,?_⟩
  intro p a b A B x X y Y _ p16 px xx dx xp pA AB dA Bp bx db YA dY axis w z
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have pr:=zero_lt_one.trans_le p1
  let W:=4*(p:ℝ)^(ε/2)
  have w1:1≤W:=one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_rpow p1 et.le)
  rcases le_total ((b:ℝ)*X*Y*B) ((W*p)^2) with cap|large
  · apply (area p a b A B x X y Y p16 px xx dx xp pA AB dA Bp bx db YA dY w1 cap (.inl axis) w z).trans
    calc
      _ = 4*D*(p:ℝ)^(-(1/14)+ε:ℝ):=by
        dsimp only [W]
        rw [show -(1/14)+ε=ε/2+(-(1/14)+ε/2) by ring,rpow_add pr (ε/2)];ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_add_of_nonneg_right e0) (by positivity)
  let f (k l h j:ℕ):=hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
    (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)
  have price (k:ℕ) (hk:k∈Ioc a b) (l:ℕ) (hl:l∈Ioc A B)
      (h:ℕ) (hh:h∈Ioc x X) (j:ℕ) (hj:j∈Ioc y Y):‖f k l h j‖≤E*(p:ℝ)^(-(5:ℝ)):=by
    have ak:=(mem_Ioc.mp hk).1
    have Al:=(mem_Ioc.mp hl).1
    have xh:=(mem_Ioc.mp hh).1
    have yj:=(mem_Ioc.mp hj).1
    have bk:(b:ℝ)≤2*k:=by exact_mod_cast (show b≤2*k by omega)
    have Bh:(B:ℝ)≤2*l:=by exact_mod_cast (show B≤2*l by omega)
    have Xh:(X:ℝ)≤2*h:=by exact_mod_cast (show X≤2*h by omega)
    have Yj:(Y:ℝ)≤2*j:=by exact_mod_cast (show Y≤2*j by omega)
    refine decay (Fact.out:p.Prime).pos (Nat.zero_lt_of_lt ak) (Nat.zero_lt_of_lt Al)
      (Nat.zero_lt_of_lt xh) (Nat.zero_lt_of_lt yj) ?_ w z
    apply le_of_mul_le_mul_left _ (show 0<(16:ℝ)*p^2 by positivity)
    calc
      _ = (W*p)^2:=by
        dsimp only [W]
        rw [mul_pow,mul_pow,←rpow_mul_natCast pr.le,show ε/2*(↑(2:ℕ):ℝ)=ε by norm_num];ring
      _ ≤ (b:ℝ)*X*Y*B:=large
      _ ≤ (2*(k:ℝ))*(2*h)*(2*j)*(2*l):=by gcongr
      _ = _:=by field_simp;ring
  have r:=cross_wide_aggregate (bx.trans (xx.trans xp.le)) Bp.le xp.le (YA.trans (AB.trans Bp.le))
    f (by positivity:E*(p:ℝ)^(-(5:ℝ))≥0) price
  apply r.trans
  calc
    _ = E*(p:ℝ)^(-(1:ℝ)):=by
      rw [mul_left_comm _ E,←rpow_natCast,←rpow_add pr];norm_num
    _ ≤ _:=mul_le_mul (le_add_of_nonneg_left (by positivity)) (rpow_le_rpow_of_exponent_le p1
      (by linarith)) (by positivity) (by positivity)

theorem hurwitz_cross_wide_small {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p a b A B x X y Y:ℕ) [Fact p.Prime],16≤p →
    0<x → x≤X → X≤2*x → X<p → 0<A → A≤B → B≤2*A → B<p →
    b≤x → b≤2*(a+1) → Y≤A → Y≤2*(y+1) →
    (b:ℝ)*X*Y*B≤((p:ℝ)^(1-1/14:ℝ))^2 →
    ∀w z:Bool,‖∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,
      hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
        (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨C,c0,area⟩:=hurwitz_cross_wide_area ep
  refine ⟨C,c0,?_⟩
  intro p a b A B x X y Y _ p16 px xx dx xp pA AB dA Bp bx db YA dY sm w z
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have cap:(b:ℝ)*X*Y*B≤(1*(p:ℝ))^2:=by
    apply sm.trans
    rw [one_mul]
    exact pow_le_pow_left₀ (by positivity) ((rpow_le_rpow_of_exponent_le p1
      (show (1:ℝ)-1/14≤1 by norm_num)).trans_eq (rpow_one _)) 2
  simpa only [mul_one] using
    area p a b A B x X y Y p16 px xx dx xp pA AB dA Bp bx db YA dY le_rfl cap (.inr sm) w z

end YoungWu
end

-- CrossSliceDecay
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu.HurwitzCrossBox


theorem Support.high {τ:ℝ} (t0:0<τ):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ} {I:HurwitzCrossBox} {H K V U:ℝ},
      I.Support p H K V U → 0<H → 0<K → (p:ℝ)^(1+τ:ℝ)≤H*K →
      ∀s w z:Bool,‖I.actual p s w z‖≤C*(p:ℝ)^(-(1:ℝ)):=by
  let N:=1+6/τ
  have n1:1≤N:=le_add_of_nonneg_right (by positivity)
  have np:=zero_lt_one.trans_le n1
  obtain ⟨D,d0,radial⟩:=hurwitz_height_profile_power ((by norm_num: (3:ℝ)/4≤1).trans n1)
  obtain ⟨E,e0,short⟩:=hurwitz_height_profile_power (by norm_num: (3:ℝ)/4≤1)
  refine ⟨D*E,by positivity,?_⟩
  intro p I H K V U a h0 k0 cap s w z
  have pp:0<p:=(Nat.zero_lt_of_lt a.ab).trans a.bp
  have p1:1≤(p:ℝ):=by exact_mod_cast pp
  have pr:=zero_lt_one.trans_le p1
  rw [actual,weighted,value]
  let C:=D*E*(p:ℝ)^(-(5:ℝ))
  have c0:0≤C:=by unfold C;positivity
  apply le_trans _ (show (p:ℝ)^4*C=D*E*(p:ℝ)^(-(1:ℝ)) by
    unfold C;rw [mul_left_comm,←rpow_natCast,←rpow_add pr];norm_num).le
  refine cross_wide_aggregate a.bp.le a.Bp.le a.xp.le a.yp.le _ c0 ?_
  intro k hk l hl h hh j hj
  have kp:=Nat.zero_lt_of_lt (mem_Ioc.mp hk).1
  have hp:=Nat.zero_lt_of_lt (mem_Ioc.mp hh).1
  have lp:=Nat.zero_lt_of_lt (mem_Ioc.mp hl).1
  have jp:=Nat.zero_lt_of_lt (mem_Ioc.mp hj).1
  have price:‖(hurwitzCrossPoint p s k l h j:ℂ)‖≤1:=by
    have q:1/(p:ℝ)≤1:=(div_le_one pr).mpr p1
    have u:0≤1/(p:ℝ):=by positivity
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le,hurwitzCrossPoint]
    split_ifs <;> constructor <;> linarith
  let A:=(k:ℝ)*h/p
  let B:=(l:ℝ)*j/p
  have ap:0<A:=by unfold A;positivity
  have bp:0<B:=by unfold B;positivity
  have eq:=hurwitz_layer_grid_weight pp w z ((k,l),(h,j))
  change (p:ℂ)*(hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l)))=
    hurwitzNormalizedSignedProfile w A*conj (hurwitzNormalizedSignedProfile z B) at eq
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) price).trans
  apply (le_mul_of_one_le_left (norm_nonneg _) p1).trans
  nth_rw 1 [←Complex.norm_natCast]
  rw [←norm_mul,eq,norm_mul,RCLike.norm_conj]
  apply (mul_le_mul (radial w ap) (short z bp) (norm_nonneg _) (by positivity)).trans
  have al:(p:ℝ)^τ≤A:=by
    unfold A
    rw [le_div_iff₀ pr,mul_comm,show (p:ℝ)*(p:ℝ)^τ=(p:ℝ)^(1+τ:ℝ) by rw [rpow_add pr,rpow_one]]
    apply cap.trans
    rw [mul_comm H]
    exact mul_le_mul (a.Ka.le.trans (Nat.cast_le.mpr (mem_Ioc.mp hk).1))
      (a.Hx.le.trans (Nat.cast_le.mpr (mem_Ioc.mp hh).1)) h0.le (by positivity)
  have bl:B^(-(1:ℝ))≤(p:ℝ):=by
    rw [rpow_neg bp.le,rpow_one,inv_le_iff_one_le_mul₀ bp]
    unfold B
    rw [mul_comm,div_mul_cancel₀ _ pr.ne']
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast lp) (by exact_mod_cast jp)
  have ah:A^(-N)≤(p:ℝ)^(-(6:ℝ)):=by
    apply (rpow_le_rpow_of_nonpos (by positivity) al (neg_nonpos.mpr np.le)).trans
    rw [←rpow_mul pr.le]
    apply rpow_le_rpow_of_exponent_le p1
    dsimp only [N];field_simp;linarith
  apply (mul_le_mul (mul_le_mul_of_nonneg_left ah d0) (mul_le_mul_of_nonneg_left bl e0)
    (by positivity) (by positivity)).trans
  unfold C
  exact le_of_eq (by
    rw [show (-(5:ℝ)) = -(6:ℝ)+1 by norm_num,rpow_add pr,rpow_one]
    ring)

end YoungWu.HurwitzCrossBox
end

-- CrossOrbitActual
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzCrossActualWindow (p:ℕ) (H K V U:ℝ) (s w z:Bool):ℂ:=
  hurwitzCrossWindowSum p H K V U (fun k l h j=>
    hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
      (hurwitzCrossPoint p s k l h j:ℂ))

end YoungWu
end

-- RSDirected
section
open Finset Real
namespace YoungWu.Band.Directed
noncomputable section

variable {p : ℕ} [Fact p.Prime] {k v h u : ℕ} {I : HurwitzCrossBox}

def delta (p n : ℕ) : ℝ := if p ∣ n then p else 1
def bias (p : ℕ) (x : ZMod p) : ℂ := if x=0 then (p:ℂ)-1 else -1
def rate (p : ℕ) := (p:ℂ)⁻¹ * ((p:ℂ)-1)⁻¹

def fullKernel (a : (ZMod p)ˣ) (x y : ZMod p) : ℂ :=
  if x = 0 ∨ y = 0 then 0
  else (if x = (a:ZMod p)*y then 1 else 0) - ((p:ℂ)-1)⁻¹

def project (a : (ZMod p)ˣ) : Matrix := fun k v h u =>
  if h.Coprime k ∧ u.Coprime v then
    fullKernel a ((h:ZMod p)*(v:ZMod p)) ((k:ZMod p)*(u:ZMod p)) else 0

def plain (a : (ZMod p)ˣ) : Matrix := fun k v h u =>
  if h.Coprime k ∧ u.Coprime v then hurwitzUnequalKernel a k h u v else 0

theorem full_identity (a : (ZMod p)ˣ) (x y : ZMod p) :
    fullKernel a x y - ((if x = (a:ZMod p)*y then 1 else 0) - (p:ℂ)⁻¹) =
      -(rate p * bias p x * bias p y) := by
  have pp := (Fact.out : p.Prime).pos
  have p0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pp.ne'
  have p1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)
  have an : (a:ZMod p) ≠ 0 := a.ne_zero
  unfold fullKernel rate bias
  by_cases s : x = 0
  · subst x
    by_cases t : y = 0
    · simp [t] <;> field_simp <;> ring
    · simp [Ne.symm (mul_ne_zero an t),t] <;> field_simp <;> ring
  · by_cases t : y = 0
    · simp [s,t] <;> field_simp <;> ring
    · simp only [s,t,or_self,ite_false]
      rw [sub_sub_sub_cancel_left]
      field_simp
      ring

theorem delta_nonneg (p n : ℕ) : 0 ≤ delta p n := by
  unfold delta
  split <;> positivity

theorem delta_sum (p : ℕ) [Fact p.Prime] (L M : ℕ) :
    ∑ n ∈ Ioc L M, delta p n ≤ 2*(M:ℝ) := by
  have pp := (Fact.out : p.Prime).pos
  calc
    _ ≤ ∑ n ∈ Ioc L M, ((if p ∣ n then (p:ℝ) else 0)+1) := by
      apply sum_le_sum
      intro n _
      unfold delta
      split <;> simp
    _ = ((M/p-L/p:ℕ):ℝ)*p + ((M-L:ℕ):ℝ) := by
      rw [sum_add_distrib,← sum_filter,hurwitz_divisor_window pp]
      simp [sum_const,Nat.card_Ioc,nsmul_eq_mul]
    _ ≤ _ := by
      have h : (M/p-L/p)*p ≤ M :=
        (Nat.mul_le_mul_right p (Nat.sub_le ..)).trans (Nat.div_mul_le_self M p)
      have l : ((M/p-L/p:ℕ):ℝ)*p ≤ M := by exact_mod_cast h
      have r : ((M-L:ℕ):ℝ) ≤ M := by exact_mod_cast Nat.sub_le M L
      linarith

theorem rate_bound (p : ℕ) [Fact p.Prime] : ‖rate p‖ ≤ 2/(p:ℝ)^2 := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
    have c : (p:ℂ)-1 = ((p-1:ℕ):ℂ) := by
      rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one]
    rw [c,Complex.norm_natCast,Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one]
  rw [rate,norm_mul,norm_inv,norm_inv,e,Complex.norm_natCast]
  have s : 0 < (p:ℝ)-1 := by linarith
  have t : 0 < (p:ℝ) := by linarith
  field_simp
  linarith

theorem bias_bound (p : ℕ) [Fact p.Prime] (n : ℕ) {x : ZMod p} (nx : x ≠ 0) :
    ‖bias p ((n:ZMod p)*x)‖ ≤ delta p n := by
  simp only [bias,mul_eq_zero,nx,or_false,ZMod.natCast_eq_zero_iff,delta]
  split
  · have c : (p:ℂ) - 1 = ((p-1:ℕ):ℂ) := by
      rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one]
    rw [c,Complex.norm_natCast]
    exact_mod_cast Nat.sub_le p 1
  · simp

theorem gap_bound (a : (ZMod p)ˣ) (hk : 0 < k) (kp : k < p)
    (hv : 0 < v) (vp : v < p) (h u : ℕ) :
    ‖project a k v h u - plain a k v h u‖ ≤
      2/(p:ℝ)^2 * delta p h * delta p u := by
  have kn : (k:ZMod p) ≠ 0 :=
    fun z => Nat.not_dvd_of_pos_of_lt hk kp ((ZMod.natCast_eq_zero_iff ..).mp z)
  have vn : (v:ZMod p) ≠ 0 :=
    fun z => Nat.not_dvd_of_pos_of_lt hv vp ((ZMod.natCast_eq_zero_iff ..).mp z)
  have l := delta_nonneg p h
  have r := delta_nonneg p u
  unfold project plain
  split
  · rw [hurwitzUnequalKernel,mul_assoc,full_identity,norm_neg,norm_mul,norm_mul]
    rw [mul_comm (k:ZMod p)]
    exact mul_le_mul (mul_le_mul (rate_bound p) (bias_bound p h vn) (norm_nonneg _)
      (by positivity)) (bias_bound p u kn) (norm_nonneg _) (by positivity)
  · rw [sub_zero,norm_zero];positivity

theorem matrix_bound (a : (ZMod p)ˣ) (bp : I.b < p) (Bp : I.B < p) :
    ‖I.value (project a) - I.value (plain a)‖ ≤
      I.b * (I.B:ℝ) * (2/(p:ℝ)^2 * (2*I.X) * (2*I.Y)) := by
  let T := 2/(p:ℝ)^2
  have t : 0 ≤ T := by unfold T;positivity
  simp only [HurwitzCrossBox.value,← sum_sub_distrib]
  calc
    _ ≤ ∑ _k ∈ Ioc I.a I.b, ∑ _v ∈ Ioc I.A I.B,
        ∑ h ∈ Ioc I.x I.X, ∑ u ∈ Ioc I.y I.Y, T * delta p h * delta p u := by
      refine (norm_sum_le ..).trans (sum_le_sum fun k hk => ?_)
      refine (norm_sum_le ..).trans (sum_le_sum fun v hv => ?_)
      refine (norm_sum_le ..).trans (sum_le_sum fun h _ => ?_)
      exact (norm_sum_le ..).trans (sum_le_sum fun u _ => gap_bound a
        (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1) ((mem_Ioc.mp hk).2.trans_lt bp)
        (Nat.zero_lt_of_lt (mem_Ioc.mp hv).1) ((mem_Ioc.mp hv).2.trans_lt Bp) h u)
    _ = ((I.b-I.a:ℕ):ℝ) * (((I.B-I.A:ℕ):ℝ) *
        (T * (∑ h ∈ Ioc I.x I.X, delta p h) * ∑ u ∈ Ioc I.y I.Y, delta p u)) := by
      simp only [← mul_sum,← sum_mul,sum_const,Nat.card_Ioc,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [mul_assoc (I.b:ℝ)]
      have q : 0 ≤ ∑ n ∈ Ioc I.y I.Y, delta p n :=
        sum_nonneg fun _ _ => delta_nonneg ..
      have u := mul_le_mul (mul_le_mul_of_nonneg_left (delta_sum p I.x I.X) t)
        (delta_sum p I.y I.Y) q (by positivity)
      have r := mul_nonneg (mul_nonneg t (sum_nonneg (fun n (_ : n ∈ Ioc I.x I.X) =>
        delta_nonneg p n))) q
      exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le ..))
        (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le ..)) u r (by positivity)) (by positivity)
          (by positivity)

theorem plain_eq (I : HurwitzCrossBox) (a : (ZMod p)ˣ) :
    I.value (plain a) =
      ∑ k ∈ Ioc I.a I.b, ∑ h ∈ (Ioc I.x I.X).filter (fun h => h.Coprime k),
        ∑ v ∈ Ioc I.A I.B, ∑ u ∈ (Ioc I.y I.Y).filter (fun u => u.Coprime v),
          hurwitzUnequalKernel a k h u v := by
  rw [HurwitzCrossBox.value]
  simp_rw [sum_filter]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  by_cases z : h.Coprime k
  · rw [if_pos z]
    refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
    unfold plain
    by_cases w : u.Coprime v
    · rw [if_pos (And.intro z w),if_pos w]
    · rw [if_neg (show ¬(h.Coprime k ∧ u.Coprime v) from fun e => w e.2),if_neg w]
  · simp [plain,z]

theorem directed_sum {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) (I : HurwitzCrossBox),
      I.b < p → I.B < p →
      ‖I.value (project a)‖ ≤
        C*(p:ℝ)^ε*I.b*((I.Y:ℝ)+I.B) + I.b*(I.B:ℝ)*(2/(p:ℝ)^2*(2*I.X)*(2*I.Y)) := by
  obtain ⟨A,ha,h⟩ := hurwitz_modular_directed_fourier (show 0 < ε/3 by positivity)
  obtain ⟨B,hb,g⟩ := hurwitz_modular_log_budget (show 0 < ε/3 by positivity)
  refine ⟨A*B^2,by positivity,?_⟩
  intro p inst a I b l
  have pp := (Fact.out : p.Prime).pos
  have q : 0 < (p:ℝ) := Nat.cast_pos.mpr pp
  have t := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast pp)
  apply (norm_le_norm_sub_add _ (I.value (plain a))).trans
  rw [add_comm]
  apply add_le_add _ (matrix_bound a b l)
  rw [plain_eq]
  apply (h p a (fun _ => I.x) I.X I.A I.B I.a I.b (fun _ => I.y) I.Y l b).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (g pp).1 2)
    (by positivity)).trans_eq
  rw [show (p:ℝ)^ε=(p:ℝ)^(ε/3)*((p:ℝ)^(ε/3))^2 by
    rw [← Real.rpow_mul_natCast q.le,← Real.rpow_add q];congr 1;push_cast;ring]
  ring

end
end YoungWu.Band.Directed

open Finset Real
namespace YoungWu.Band.Directed
noncomputable section

variable {P D q H K V U Z : ℝ}

theorem small_denominators (po : 1 ≤ P) (qo : 1 ≤ q) (dp : 0 < D)
    (dsmall : 16*D < q)
    (h : 1/2 ≤ H) (k : 1/2 ≤ K) (v : 1/2 ≤ V) (u : 1/2 ≤ U)
    (a : H*K ≤ P*D) (b : V*U ≤ P*D)
    (r : K*U*q^2 ≤ H*V) (s : K*V*q^2 ≤ 16*H*U) :
    2*K < P ∧ 2*V < P := by
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have vp : 0 < V := by linarith
  have up : 0 < U := by linarith
  have qp : 0 < q := by linarith
  have pp : 0 < P := by linarith
  have hc : H ≤ 2*(P*D) := by linarith [mul_le_mul_of_nonneg_left k hp.le]
  have qc : 16*(P*D) < P*q := by linarith [mul_lt_mul_of_pos_left dsmall pp]
  have l : (K*q)^2 ≤ (4*H)^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos up vp)
    calc
      _ = (K*U)*(K*V*q^2) := by ring
      _ ≤ H*V*(16*H*U) := by
        have t : K*U ≤ H*V := (le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ qo : 1 ≤ q^2)).trans r
        exact mul_le_mul t s (by positivity) (by positivity)
      _ = _ := by ring
  have j : (V*q)^2 ≤ (8*(P*D))^2 := by
    apply le_of_mul_le_mul_left _ kp
    calc
      _ = (K*V*q^2)*V := by ring
      _ ≤ 16*H*U*V := mul_le_mul_of_nonneg_right s vp.le
      _ = 16*H*(V*U) := by ring
      _ ≤ 16*(2*(P*D))*(P*D) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) b (by positivity) (by positivity)
      _ ≤ K*(8*(P*D))^2 := by
        linarith [mul_le_mul_of_nonneg_right k (sq_nonneg (8*(P*D)))]
  constructor
  · apply lt_of_mul_lt_mul_right _ qp.le
    linarith [le_of_sq_le_sq l (by positivity)]
  · apply lt_of_mul_lt_mul_right _ qp.le
    linarith [le_of_sq_le_sq j (by positivity)]

theorem normalized_products (qo : 1 ≤ q)
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (r : K*U*q^2 ≤ H*V) (s : K*V*q^2 ≤ 16*H*U) :
    K*U ≤ √(H*K*V*U)/q ∧ K*V ≤ 4*√(H*K*V*U)/q := by
  have qp : 0 < q := by linarith
  rw [le_div_iff₀ qp,le_div_iff₀ qp]
  have l := Real.sq_sqrt (show 0 ≤ H*K*V*U by positivity)
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [l]
    linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ K*U by positivity)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (4:ℝ),l]
    linarith only [mul_le_mul_of_nonneg_left s (show 0 ≤ K*V by positivity)]

theorem cost_conversion {C R M L X Y : ℝ} (pp : 0 < P)
    (d : 1 ≤ D) (e : 1 ≤ R) (qo : 1 ≤ q) (cap : q ≤ P) (c : 0 ≤ C)
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (a : H*K ≤ P*D) (b : V*U ≤ P*D)
    (r : K*U*q^2 ≤ H*V) (s : K*V*q^2 ≤ 16*H*U)
    (m : 0 ≤ M) (l : 0 ≤ L) (x : 0 ≤ X) (y : 0 ≤ Y)
    (mb : M ≤ 2*K) (lb : L ≤ 2*V) (xb : X ≤ 2*H) (yb : Y ≤ 2*U) :
    C*R*M*(Y+L)+M*L*(2/P^2*(2*X)*(2*Y)) ≤
      √(H*K*V*U)*((20*C+128)*(q⁻¹*D*R)) := by
  have qp : 0 < q := by linarith
  have dp : 0 < D := by linarith
  have rp : 0 < R := by linarith
  let Z := √(H*K*V*U)
  have zz : 0 ≤ Z := Real.sqrt_nonneg _
  have z2 : Z^2 = H*K*V*U := Real.sq_sqrt (by positivity)
  have z : Z ≤ P*D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [z2,mul_assoc (H*K) V,sq (P*D)]
    exact mul_le_mul a b (by positivity) (by positivity)
  obtain ⟨u1,u2⟩ := normalized_products qo hp kp vp up r s
  have main : C*R*M*(Y+L) ≤ C*R*(20*(Z/q)*D) := by
    rw [mul_assoc (C*R)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (mul_le_mul mb (add_le_add yb lb) (by positivity) (by positivity)).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) d)
    unfold Z
    rw [mul_div_assoc] at u2
    linarith only [u1,u2]
  have h : Z/P^2 ≤ D/q := by
    apply (div_le_div_iff₀ (by positivity) qp).mpr
    exact (mul_le_mul z cap qp.le (by positivity)).trans_eq (by ring)
  have corr : M*L*(2/P^2*(2*X)*(2*Y)) ≤ 128*Z*(D/q)*R := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) e)
    calc
      _ ≤ (2*K)*(2*V)*(2/P^2*(2*(2*H))*(2*(2*U))) := by gcongr
      _ = 128 * Z^2 / P^2 := by rw [z2];ring
      _ = 128*Z*(Z/P^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  exact (add_le_add main corr).trans_eq (by unfold Z;ring)

theorem q_large (pp : 0 < P) (big : 500 ≤ log P) {τ : ℝ} (t : τ ≤ 1/100) :
    16*P^τ < P^(1/14:ℝ) := by
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow pp,Real.log_rpow pp]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<16 by norm_num),
    mul_le_mul_of_nonneg_right t (show 0 ≤ log P by linarith)]

set_option maxHeartbeats 550000 in
theorem one_direction {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} [Fact p.Prime] {τ H K V U : ℝ},
      500 ≤ Real.log p → 0 ≤ τ → τ ≤ 1/100 →
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) →
      K*U*(p:ℝ)^(4/7:ℝ) ≤ H*V → K*V*(p:ℝ)^(1/7:ℝ) ≤ 16*H*U →
      ∀ {N : ℕ} {I : HurwitzCrossBox}, I.Support N H K V U →
      ∀ c : (ZMod p)ˣ, ‖I.value (project c)‖ ≤
        √(H*K*V*U)*(C*(p:ℝ)^(-(1/14:ℝ)+τ+ε)) := by
  obtain ⟨C,hc,f⟩ := directed_sum ep
  refine ⟨20*C+128,by positivity,?_⟩
  intro p inst τ H K V U big t tb h k v u a b low skew N I hi c
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have D := one_le_rpow po t
  have R := one_le_rpow po ep.le
  have q := one_le_rpow po (show 0 ≤ (1/14:ℝ) by norm_num)
  have l : (p:ℝ)^(1/14:ℝ) ≤ p :=
    (rpow_le_rpow_of_exponent_le po (show (1/14:ℝ) ≤ 1 by norm_num)).trans_eq (rpow_one _)
  have q2 : ((p:ℝ)^(1/14:ℝ))^2 = (p:ℝ)^(1/7:ℝ) := by
    rw [← Real.rpow_mul_natCast pp.le];norm_num
  have w : 0 ≤ K*U := mul_nonneg (by linarith) (by linarith)
  have r : K*U*((p:ℝ)^(1/14:ℝ))^2 ≤ H*V := by
    rw [q2]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le po
      (by norm_num : (1/7:ℝ) ≤ 4/7)) w).trans low
  rw [← q2] at skew
  rw [Real.rpow_add pp,Real.rpow_one] at a b
  obtain ⟨kk,vv⟩ := small_denominators po q (by positivity) (q_large pp big tb) h k v u a b r skew
  have kb : I.b < p := by exact_mod_cast hi.bK.trans_lt kk
  have vb : I.B < p := by exact_mod_cast hi.BV.trans_lt vv
  apply (f p c I kb vb).trans
  rw [Real.rpow_add pp,Real.rpow_add pp,Real.rpow_neg pp.le]
  exact cost_conversion pp D R q l hc (by linarith) (by linarith) (by linarith) (by linarith)
    a b r skew (by positivity) (by positivity) (by positivity) (by positivity)
    hi.bK hi.BV hi.XH hi.YU

end
end YoungWu.Band.Directed
end

-- RSTailWeight
section
open Real
open private YoungWu.hz_normalized_kernel from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
namespace YoungWu.Band
noncomputable section

def tailWeight (v : Quad) :=
  mass 1 2 (-(1/2)) v.1 * mass 1 2 (-(1/2)) v.2

theorem tailWeight_nonneg (v : Quad) : 0 ≤ tailWeight v :=
  mul_nonneg (mass_nonneg ..) (mass_nonneg ..)

theorem tailWeight_sum : Summable tailWeight := by
  have s := mass_sum 1 (by norm_num : |-(1/2:ℝ)| ≤ 1/2)
  exact summable_mul_of_summable_norm s.norm s.norm

variable {p : ℕ} [Fact p.Prime] {v : Quad} {T σ ρ : ℝ}

theorem large_radial (p : ℕ) [Fact p.Prime] {x : Pair}
    (hl : 0 < x.1) (hr : 0 < x.2) (h : ¬(x.1 ≤ p^2 ∧ x.2 ≤ p^2)) :
    mass p 8 (-(1/2)) x ≤ (p:ℝ)^(-6:ℝ) * mass p 2 (-(1/2)) x := by
  have pp := (Fact.out : p.Prime).pos
  have a : p^2 ≤ x.1*x.2 := by
    rcases not_and_or.mp h with u|u
    · exact (le_of_not_ge u).trans (Nat.le_mul_of_pos_right _ hr)
    · exact (le_of_not_ge u).trans (Nat.le_mul_of_pos_left _ hl)
  let t := ((x.1*x.2:ℕ):ℝ)/p
  have pt : (p:ℝ) ≤ t :=
    (le_div_iff₀ (Nat.cast_pos.mpr pp)).mpr (by rw [← sq];exact_mod_cast a)
  have tp := lt_of_lt_of_le (Nat.cast_pos.mpr pp) pt
  have e : mass p 8 (-(1/2)) x = t^(-6:ℝ) * mass p 2 (-(1/2)) x := by
    rw [mass_eq p 8 _ _ hl.ne' hr.ne',mass_eq p 2 _ _ hl.ne' hr.ne']
    rw [show (-8:ℝ) = -6 + -2 by norm_num,Real.rpow_add tp]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr pp) pt (by norm_num)) (mass_nonneg ..)

theorem standard_mass (p : ℕ) [Fact p.Prime] (v : Quad) :
    (p:ℝ)^(-6:ℝ) * (mass p 2 (-(1/2)) v.1 * mass p 2 (-(1/2)) v.2) =
      (p:ℝ)^(-2:ℝ) * tailWeight v := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have e : (p:ℝ)^(-2:ℝ) = (p:ℝ)^(-6:ℝ) * (p:ℝ)^(2:ℝ) * (p:ℝ)^(2:ℝ) := by
    rw [← Real.rpow_add pp,← Real.rpow_add pp];norm_num
  simp only [tailWeight,mass,e,Nat.cast_one,Real.one_rpow,one_mul]
  ring

theorem side_line (sp : 0 < σ) (rp : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {T : ℝ}, 1 ≤ T → ∀ v : Quad,
      ‖sideTerm p T v‖ ≤ C * (mass p σ (-(1/2)) v.1 * mass p ρ (-(1/2)) v.2) := by
  have h := (by norm_num : |-(1/2:ℝ)| ≤ 1/2)
  have a := (by norm_num : -(1/2:ℝ) ≠ 0)
  obtain ⟨A,ha,f⟩ := edge_bound_box (show 0≤1 by decide) h a sp rp
  obtain ⟨B,hb,g⟩ := edge_bound_box le_rfl h a sp rp
  refine ⟨A+B,by positivity,?_⟩
  intro p inst T ht v
  have tp := zero_lt_one.trans_le ht
  have tx := Real.rpow_le_one_of_one_le_of_nonpos ht
    (show 2 * -(1/2:ℝ) ≤ 0 by norm_num)
  apply (YoungWu.hz_normalized_kernel (top p v) (bottom p v)
    (fun κ => side p T κ v)).trans
  simp only [side,high,norm_neg]
  apply (add_le_add (f p tp v) (g p tp v)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_right ha tx)
    (mul_le_of_le_one_right hb tx)) (mul_nonneg (mass_nonneg ..) (mass_nonneg ..))

def allPos (v : Quad) : Prop :=
  (0 < v.1.1 ∧ 0 < v.1.2) ∧ (0 < v.2.1 ∧ 0 < v.2.2)

theorem side_nonzero (h : sideTerm p T v ≠ 0) : allPos v := by
  have b : ¬(top p v = 0 ∨ bottom p v = 0) := by
    intro e
    exact h (by simp [sideTerm,pairKernel,primeParityKernel,e])
  rcases not_or.mp b with ⟨f,g⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact Nat.pos_of_ne_zero fun q => f (by simp [top,q])
  · exact Nat.pos_of_ne_zero fun q => g (by simp [bottom,q])
  · exact Nat.pos_of_ne_zero fun q => f (by simp [top,q])
  · exact Nat.pos_of_ne_zero fun q => g (by simp [bottom,q])

theorem outside_line :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {T : ℝ}, 1 ≤ T →
      ∀ v : Quad, allPos v → ¬inside p v →
        ‖sideTerm p T v‖ ≤ C * ((p:ℝ)^(-2:ℝ) * tailWeight v) := by
  obtain ⟨A,ha,f⟩ := side_line (σ:=8) (ρ:=2) (by norm_num) (by norm_num)
  obtain ⟨B,hb,g⟩ := side_line (σ:=2) (ρ:=8) (by norm_num) (by norm_num)
  refine ⟨A+B,by positivity,?_⟩
  intro p inst T ht v hv h
  have z : 0 ≤ (p:ℝ)^(-2:ℝ) * tailWeight v :=
    mul_nonneg (by positivity) (tailWeight_nonneg v)
  rcases not_and_or.mp h with l|r
  · apply (f p ht v).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) z)
    apply mul_le_mul_of_nonneg_left _ ha
    rw [← standard_mass,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (large_radial p hv.1.1 hv.1.2 l) (mass_nonneg ..)
  · apply (g p ht v).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) z)
    apply mul_le_mul_of_nonneg_left _ hb
    rw [← standard_mass,mul_left_comm ((p:ℝ)^(-6:ℝ))]
    exact mul_le_mul_of_nonneg_left (large_radial p hv.2.1 hv.2.2 r) (mass_nonneg ..)

theorem cut_cost :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {T : ℝ}, 1 ≤ T →
      ∀ (w : Quad → ℝ), (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
        (∀ v, allPos v → inside p v → w v = 1) →
      ‖sideTotal p T - ∑' v, (w v:ℂ) * sideTerm p T v‖ ≤ C * (p:ℝ)^(-2:ℝ) := by
  obtain ⟨A,ha,f⟩ := outside_line
  have x : 0 ≤ ∑' v, tailWeight v := tsum_nonneg tailWeight_nonneg
  refine ⟨A * (∑' v, tailWeight v),by positivity,?_⟩
  intro p inst T ht w hw full
  have q := sideTerm_sum p (zero_lt_one.trans_le ht)
  let M := A*(p:ℝ)^(-2:ℝ)
  have m : 0 ≤ M := by unfold M;positivity
  let F := fun v => (w v:ℂ) * sideTerm p T v
  have u : Summable F := by
    apply q.norm.of_norm_bounded
    intro v
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw v).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw v).2
  have h (v : Quad) : ‖sideTerm p T v - F v‖ ≤ M * tailWeight v := by
    have n := mul_nonneg m (tailWeight_nonneg v)
    by_cases r : sideTerm p T v = 0
    · simpa [F,r] using n
    have b := side_nonzero r
    by_cases i : inside p v
    · simpa [F,full v b i] using n
    rw [show sideTerm p T v - F v = ((1-w v:ℝ):ℂ) * sideTerm p T v by simp [F,sub_mul]]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hw v).2)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hw v).1)).trans
    exact (f p ht v b i).trans_eq (mul_assoc ..).symm
  change ‖(∑' v, sideTerm p T v) - (∑' v, F v)‖ ≤ _
  rw [← q.tsum_sub u]
  apply (norm_tsum_le_tsum_norm (q.sub u).norm).trans
  apply ((q.sub u).norm.tsum_le_tsum h (tailWeight_sum.mul_left M)).trans_eq
  rw [tsum_mul_left]
  unfold M
  ring

end
end YoungWu.Band
end

-- RSPrimitiveTail
section
namespace YoungWu.Band
open scoped Classical
noncomputable section

def contracted : Quad → Quad := Function.extend expandPair (fun i => i.1.1) id

theorem contracted_expand (i : indexSet) : contracted (expandPair i) = i.1.1 :=
  expand_injective.extend_apply (fun j => j.1.1) (id : Quad → Quad) i

theorem contracted_cover (p : ℕ) (v : Quad) (ha : allPos v) (hi : inside p v) :
    coverSum p (contracted v) = 1 := by
  obtain ⟨i,rfl⟩ := in_expansion v ha
  rw [contracted_expand]
  apply cover_full i.2.1.1
  obtain ⟨_,h,k⟩ := i.2
  exact ⟨⟨(Nat.le_mul_of_pos_left _ h).trans hi.1.1,(Nat.le_mul_of_pos_left _ h).trans hi.1.2⟩,
    (Nat.le_mul_of_pos_left _ k).trans hi.2.1,(Nat.le_mul_of_pos_left _ k).trans hi.2.2⟩

variable {p : ℕ} [Fact p.Prime] {T : ℝ}

theorem contracted_series (p : ℕ) [Fact p.Prime] (tp : 0 < T) :
    HasSum (fun v => (coverSum p (contracted v):ℂ) * sideTerm p T v)
      (sumCut p (primitiveSide p T)) := by
  let F : Quad → ℂ := fun v => (coverSum p (contracted v):ℂ) * sideTerm p T v
  have s : Summable F := by
    apply (sideTerm_sum p tp).norm.of_norm_bounded
    intro v
    obtain ⟨l,r⟩ := cover_bounds p (contracted v)
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l]
    exact mul_le_of_le_one_left (norm_nonneg _) r
  have zero (v : Quad) (hv : v∉Set.range expandPair) : F v = 0 := by
    have e : sideTerm p T v = 0 := by
      by_contra n
      exact hv (in_expansion v (side_nonzero n))
    rw [show F v = (coverSum p (contracted v):ℂ) * sideTerm p T v from rfl,e,mul_zero]
  let G := fun i : Quad × Pair => (coverSum p i.1:ℂ) * grouped p T i
  have support : Function.support G ⊆ indexSet := by
    intro i h
    by_contra n
    exact h (by simp [G,grouped,n])
  have a : HasSum G (∑' v, F v) := by
    apply (hasSum_subtype_iff_of_support_subset support).mp
    apply ((expand_injective.hasSum_iff (f:=F) zero).mpr s.hasSum).congr_fun
    intro i
    simp only [Function.comp_apply,G,F,contracted_expand]
    simp only [grouped,ite_eq_left i.property,sideTerm,expandPair,scale_pairKernel]
  have b : HasSum (fun v => (coverSum p v:ℂ) * primitiveSide p T v) (∑' v, F v) :=
    a.prod_fiberwise fun v =>
      ((side_reindex p tp).summable.prod_factor v).hasSum.mul_left (coverSum p v:ℂ)
  rw [← b.unique (sumCut_series p (primitive_sum p tp).summable)]
  exact s.hasSum

theorem truncated_both :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {T : ℝ}, 1 ≤ T →
      ‖sideTotal p T - sumCut p (sideTerm p T)‖ ≤ C*(p:ℝ)^(-2:ℝ) ∧
      ‖sideTotal p T - sumCut p (primitiveSide p T)‖ ≤ C*(p:ℝ)^(-2:ℝ) := by
  obtain ⟨C,hc,h⟩ := cut_cost
  refine ⟨C,hc,?_⟩
  intro p inst T ht
  have tp := zero_lt_one.trans_le ht
  rw [← (sumCut_series p (sideTerm_sum p tp)).tsum_eq,← (contracted_series p tp).tsum_eq]
  exact ⟨h p ht (coverSum p) (cover_bounds p) (fun _ a i => cover_full a i),
    h p ht (fun v => coverSum p (contracted v)) (fun _ => cover_bounds ..) (contracted_cover p)⟩

end
end YoungWu.Band
end
