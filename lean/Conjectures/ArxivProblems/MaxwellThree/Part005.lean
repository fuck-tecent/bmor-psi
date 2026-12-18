import Conjectures.ArxivProblems.MaxwellThree.Part004

section

noncomputable section
open Filter Topology
namespace MaxwellCausticExtremum.ForceSection

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def fy (y r : ℝ) := y/r^3
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def hv (s y r k : ℝ) := (3*s*y-k*r^2)/r^5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def hh (s r k : ℝ) := (3*s^2-(1+k^2)*r^2)/r^5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def yy (y r : ℝ) := (3*y^2-r^2)/r^5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def cv (s y r k : ℝ) := (15*s^2*y-3*r^2*((1+k^2)*y+2*k*s))/r^7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def cc (s r k : ℝ) := (15*s^3-9*r^2*(1+k^2)*s)/r^7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def qq (s r k : ℝ) := (105*s^4-90*r^2*(1+k^2)*s^2+9*r^4*(1+k^2)^2)/r^9

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atom_derivatives {s y r k : ℝ → ℝ} {t m : ℝ} (hr : r t ≠ 0)
    (ds : HasDerivAt s (-(1+k t^2)+m*y t) t) (dy : HasDerivAt y (-k t) t)
    (dr : HasDerivAt r (-s t/r t) t) (dk : HasDerivAt k m t) :
    HasDerivAt (fun z => fy (y z) (r z)) (hv (s t) (y t) (r t) (k t)) t ∧
    HasDerivAt (fun z => hv (s z) (y z) (r z) (k z))
      (cv (s t) (y t) (r t) (k t)+m*yy (y t) (r t)) t ∧
    HasDerivAt (fun z => hh (s z) (r z) (k z))
      (cc (s t) (r t) (k t)+2*m*hv (s t) (y t) (r t) (k t)) t ∧
    HasDerivAt (fun z => cc (s z) (r z) (k z))
      (qq (s t) (r t) (k t)+3*m*cv (s t) (y t) (r t) (k t)) t := by
  have U := (dk.pow 2).const_add (1:ℝ)
  refine ⟨?_,?_,?_,?_⟩
  · convert! dy.div (dr.pow 3) (pow_ne_zero 3 hr) using 1
    dsimp [hv]; field_simp [hr]; ring
  · convert! ((((ds.const_mul 3).mul dy).sub (dk.mul (dr.pow 2))).div (dr.pow 5) (pow_ne_zero 5 hr)) using 1
    dsimp [cv,yy]; field_simp [hr]; ring
  · convert! ((((ds.pow 2).const_mul 3).sub (U.mul (dr.pow 2))).div (dr.pow 5) (pow_ne_zero 5 hr)) using 1
    dsimp [cc,hv]; field_simp [hr]; ring
  · convert! ((((ds.pow 3).const_mul 15).sub ((((dr.pow 2).const_mul 9).mul U).mul ds)).div (dr.pow 7) (pow_ne_zero 7 hr)) using 1
    dsimp [qq,cv]; field_simp [hr]; ring

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Sites where
  a : Q
  b : Q

namespace Sites

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def X (S : Sites) (p : P) (i : Fin 3) := S.a i-p.1.2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Y (S : Sites) (p : P) (i : Fin 3) := S.b i-p.2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def R (S : Sites) (p : P) (i : Fin 3) := Real.sqrt ((S.X p i)^2+(S.Y p i)^2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def sum (p : P) (f : Fin 3 → ℝ) := ∑ i, p.1.1 i*f i
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def A (S : Sites) (p : P) := sum p fun i => fy (S.X p i) (S.R p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def B (S : Sites) (p : P) := sum p fun i => fy (S.Y p i) (S.R p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def M (S : Sites) (p : P) := sum p fun i => hv (S.X p i) (S.Y p i) (S.R p i) 0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def N (S : Sites) (p : P) := sum p fun i => yy (S.Y p i) (S.R p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Pxx (S : Sites) (p : P) := sum p fun i => yy (S.X p i) (S.R p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def K (S : Sites) (p : P) := -S.M p/S.N p
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def proj (S : Sites) (p : P) (i : Fin 3) := S.X p i+S.K p*S.Y p i
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def cross (S : Sites) (p : P) := sum p fun i => hv (S.proj p i) (S.Y p i) (S.R p i) (S.K p)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def D (S : Sites) (p : P) := sum p fun i => hh (S.proj p i) (S.R p i) (S.K p)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def E (S : Sites) (p : P) := sum p fun i => cc (S.proj p i) (S.R p i) (S.K p)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def V (S : Sites) (p : P) := sum p fun i => cv (S.proj p i) (S.Y p i) (S.R p i) (S.K p)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def J (S : Sites) (p : P) := (sum p fun i => qq (S.proj p i) (S.R p i) (S.K p))-3*(S.V p)^2/S.N p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cross_zero (S : Sites) (p : P) (hn : S.N p ≠ 0) : S.cross p=0 := by
  have eq : S.cross p=S.M p+S.K p*S.N p := by
    unfold cross M N sum proj hv yy
    simp only [Fin.sum_univ_three]; ring
  rw [eq,K,div_mul_cancel₀ _ hn,add_neg_cancel]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem determinant (S : Sites) (p : P) (hn : S.N p ≠ 0) :
    S.D p*S.N p=S.Pxx p*S.N p-(S.M p)^2 := by
  have eq : S.D p=S.Pxx p+2*S.K p*S.M p+(S.K p)^2*S.N p := by
    unfold D Pxx M N sum proj hv yy hh
    simp only [Fin.sum_univ_three]; ring
  rw [eq,K]
  field_simp [hn]; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem base_smooth (S : Sites) (p : P) (hr : ∀ i, 0 < S.R p i) :
    ContDiffAt ℝ 1 S.A p ∧ ContDiffAt ℝ 1 S.B p ∧ ContDiffAt ℝ 1 S.M p ∧
    ContDiffAt ℝ 1 S.N p := by
  have sm i : ContDiffAt ℝ 1 (fun z => S.R z i) p := by
    apply ContDiffAt.sqrt
    · unfold X Y; fun_prop
    · exact (Real.sqrt_pos.mp (hr i)).ne'
  unfold A B M N fy hv yy sum X Y
  refine ⟨?_,?_,?_,?_⟩ <;> fun_prop (disch := exact pow_ne_zero _ (hr _).ne')

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem all_smooth (S : Sites) (p : P) (hr : ∀ i, 0 < S.R p i) (hn : S.N p ≠ 0) :
    ContDiffAt ℝ 1 S.K p ∧ ContDiffAt ℝ 1 S.D p ∧ ContDiffAt ℝ 1 S.E p ∧ ContinuousAt S.J p := by
  obtain ⟨_,_,dm,dn⟩ := S.base_smooth p hr
  have k : ContDiffAt ℝ 1 S.K p := dm.neg.div dn hn
  have r i : ContDiffAt ℝ 1 (fun z => S.R z i) p := by
    apply ContDiffAt.sqrt
    · unfold X Y; fun_prop
    · exact (Real.sqrt_pos.mp (hr i)).ne'
  have u i : ContDiffAt ℝ 1 (fun z => S.proj z i) p := by
    unfold proj X Y; fun_prop
  have jj : ContDiffAt ℝ 1 S.J p := by
    unfold J V qq cv sum Y
    fun_prop (disch := first | exact hn | exact pow_ne_zero _ (hr _).ne')
  refine ⟨k,?_,?_,jj.continuousAt⟩
  · unfold D hh sum; fun_prop (disch := exact pow_ne_zero _ (hr _).ne')
  · unfold E cc sum; fun_prop (disch := exact pow_ne_zero _ (hr _).ne')

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def path (p : P) (k t : ℝ) : P := ((p.1.1,p.1.2+t),p.2+t*k)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem path0 (p : P) (k : ℝ) : path p k 0=p := by simp [path]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem spatialDeriv (S : Sites) (p : P) (hr : ∀ i, 0 < S.R p i) (hn : S.N p ≠ 0) :
    fderiv ℝ S.B p (tangent (S.K p))=0 ∧ fderiv ℝ S.A p (tangent (S.K p))=S.D p ∧
    fderiv ℝ S.D p (tangent (S.K p))=S.E p ∧ fderiv ℝ S.E p (tangent (S.K p))=S.J p := by
  let k := S.K p
  let w := path p k
  have w0 : w 0=p := path0 .. 
  have dy0 : HasDerivAt (fun t : ℝ => p.2+t*k) k 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const k).const_add p.2
  have dw : HasDerivAt w (tangent k) 0 := ((hasDerivAt_const 0 p.1.1).prodMk ((hasDerivAt_id (0:ℝ)).const_add p.1.2)).prodMk dy0
  have smooth := S.all_smooth p hr hn
  let m := fderiv ℝ S.K p (tangent k)
  have dk : HasDerivAt (S.K ∘ w) m 0 := (smooth.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dw w0.symm
  have X' i : HasDerivAt (fun t => S.X (w t) i) (-1) 0 :=
    ((hasDerivAt_id (0:ℝ)).const_add p.1.2).const_sub _
  have Y' i : HasDerivAt (fun t => S.Y (w t) i) (-k) 0 :=
    dy0.const_sub _
  have R' i : HasDerivAt (fun t => S.R (w t) i) (-(S.proj p i)/S.R p i) 0 := by
    have eq := ((X' i).pow 2).add ((Y' i).pow 2)
    convert! eq.sqrt (by simpa [w0] using (Real.sqrt_pos.mp (hr i)).ne') using 1
    simp [w0,proj,R,k]; ring
  have U' i : HasDerivAt (fun t => S.proj (w t) i) (-(1+k^2)+m*S.Y p i) 0 := by
    convert! (X' i).add (dk.mul (Y' i)) using 1
    simp [w0,k]; ring
  have one i := atom_derivatives (t := 0) (s := fun t => S.proj (w t) i) (y := fun t => S.Y (w t) i)
    (r := fun t => S.R (w t) i) (k := S.K ∘ w) (m := m)
  simp only [Function.comp_apply,w0] at one
  have jet i := one i (hr i).ne' (U' i) (Y' i) (R' i) dk
  have sigma (f : Fin 3 → ℝ → ℝ) (d : Fin 3 → ℝ) (df : ∀ i, HasDerivAt (f i) (d i) 0) :
      HasDerivAt (fun t => sum (w t) (fun i => f i t)) (sum p d) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (df i).const_mul (p.1.1 i))
  have hB := sigma _ _ (fun i => (jet i).1)
  have hC := sigma _ _ (fun i => (jet i).2.1)
  have hD := sigma _ _ (fun i => (jet i).2.2.1)
  have hE := sigma _ _ (fun i => (jet i).2.2.2)
  have xforce i : HasDerivAt (fun t => fy (S.X (w t) i) (S.R (w t) i))
      (hh (S.proj p i) (S.R p i) k-k*hv (S.proj p i) (S.Y p i) (S.R p i) k) 0 := by
    convert! (X' i).div ((R' i).pow 3) (by simpa [w0] using pow_ne_zero 3 (hr i).ne') using 1
    simp only [w0,Pi.pow_apply]
    dsimp only [hh,hv,proj,k]
    field_simp [(hr i).ne']; ring
  have hA := sigma _ _ xforce
  have posN : ∀ᶠ t in 𝓝 (0:ℝ), S.N (w t) ≠ 0 := by
    have c := (S.base_smooth p hr).2.2.2.continuousAt
    exact dw.continuousAt (w0 ▸ c.eventually_ne hn)
  have flat : HasDerivAt (S.cross ∘ w) 0 0 :=
    (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq (posN.mono fun t ht => S.cross_zero _ ht)
  have hz := hC.unique flat
  have rest : S.V p+m*S.N p=0 := by
    convert hz using 1
    dsimp [V,N,sum]; simp only [Fin.sum_univ_three]; ring
  have eq (f : P → ℝ) (v : ℝ) (df : DifferentiableAt ℝ f p) (d : HasDerivAt (f ∘ w) v 0) :
      fderiv ℝ f p (tangent k)=v := (df.hasFDerivAt.comp_hasDerivAt_of_eq 0 dw w0.symm).unique d
  have zero := S.cross_zero p hn
  have base := S.base_smooth p hr
  refine ⟨(eq _ _ (base.2.1.differentiableAt (by simp)) hB).trans zero,
    eq _ _ (base.1.differentiableAt (by simp)) (hA.congr_deriv ?_),
    eq _ _ (smooth.2.1.differentiableAt (by simp)) (hD.congr_deriv ?_),
    eq _ _ (smooth.2.2.1.differentiableAt (by simp)) (hE.congr_deriv ?_)⟩
  · dsimp only [sum,D,cross] at zero ⊢; simp only [Fin.sum_univ_three] at zero ⊢
    linear_combination -k*zero
  · dsimp only [sum,E,cross] at zero ⊢; simp only [Fin.sum_univ_three] at zero ⊢
    linear_combination 2*m*zero
  · have Q : sum p (fun i => qq (S.proj p i) (S.R p i) k+3*m*cv (S.proj p i) (S.Y p i) (S.R p i) k) =
        sum p (fun i => qq (S.proj p i) (S.R p i) k)+3*m*S.V p := by
      dsimp [sum,V,k]; simp only [Fin.sum_univ_three]; ring
    rw [Q,J]
    dsimp only [k]
    field_simp [hn]
    linear_combination 3*S.V p*rest

end Sites
end MaxwellCausticExtremum.ForceSection

namespace MaxwellCausticExtremum.ForceSection.Sites

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem B_vertical (S : Sites) (p : P) (hr : ∀ i, 0 < S.R p i) :
    fderiv ℝ S.B p transverse=S.N p := by
  let w (t : ℝ) : P := (p.1,p.2+t)
  have w0 : w 0=p := by simp [w]
  have dw : HasDerivAt w transverse 0 := (hasDerivAt_const 0 p.1).prodMk ((hasDerivAt_id (0:ℝ)).const_add p.2)
  have Y' i : HasDerivAt (fun t => S.Y (w t) i) (-1) 0 := ((hasDerivAt_id (0:ℝ)).const_add p.2).const_sub _
  have X' i : HasDerivAt (fun t => S.X (w t) i) 0 0 := hasDerivAt_const (0:ℝ) (S.a i-p.1.2)
  have r' i : HasDerivAt (fun t => S.R (w t) i) (-(S.Y p i)/S.R p i) 0 := by
    have v := ((X' i).pow 2).add ((Y' i).pow 2)
    convert! v.sqrt (by simpa [w0] using (Real.sqrt_pos.mp (hr i)).ne') using 1
    simp [R,w0]; ring
  have y' i : HasDerivAt (fun t => fy (S.Y (w t) i) (S.R (w t) i)) (yy (S.Y p i) (S.R p i)) 0 := by
    convert! (Y' i).div ((r' i).pow 3) (by simpa [w0] using pow_ne_zero 3 (hr i).ne') using 1
    dsimp [yy]; simp only [w0]; field_simp [(hr i).ne']; ring
  exact (((S.base_smooth p hr).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 dw w0.symm).unique (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (y' i).const_mul (p.1.1 i)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unique_near (S : Sites) (b : P) (hr : ∀ i, 0 < S.R b i)
    (zero : S.B b=0) (one : S.N b=1) (jet : S.E b ≠ 0 ∨ S.J b<0) :
    ∃ U ∈ 𝓝 b, ∀ p ∈ U, ∀ q ∈ U, p.1.1=q.1.1 → S.B p=0 → S.B q=0 →
      0≤S.D p → 0≤S.D q → S.A p=S.A q → p=q := by
  have nb := one.trans_ne one_ne_zero
  have sm := S.all_smooth b hr nb
  apply local_unique S.B S.A S.D S.E S.J S.K b zero (S.base_smooth b hr).2.1
    ((S.B_vertical b hr).trans one)
  · have rad (i : Fin 3) : ∀ᶠ p in 𝓝 b, 0<S.R p i := by
      have cont : ContinuousAt (fun p => S.R p i) b := by unfold R X Y; fun_prop
      exact continuousAt_const.eventually_lt cont (hr i)
    filter_upwards [Filter.eventually_all.mpr rad,(S.base_smooth b hr).2.2.2.continuousAt.eventually_ne nb]
      with p hp hn
    have base := S.base_smooth p hp
    have all := S.all_smooth p hp hn
    exact ⟨base.2.1.differentiableAt (by simp),base.1.differentiableAt (by simp),
      all.2.1.differentiableAt (by simp),all.2.2.1.differentiableAt (by simp),
      (S.B_vertical p hp).trans_ne hn,S.spatialDeriv p hp hn⟩
  · rcases jet with h|h
    · rcases lt_or_gt_of_ne h with neg|pos
      · exact Or.inr (Or.inl (sm.2.2.1.continuousAt.eventually_lt continuousAt_const neg))
      · exact Or.inl (continuousAt_const.eventually_lt sm.2.2.1.continuousAt pos)
    · exact Or.inr (Or.inr (sm.2.2.2.eventually_lt continuousAt_const h))

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem base_jets (S : Sites) (l r x y : Q) (hr : ∀ i, 0<r i) (unit : ∀ i, x i^2+y i^2=1)
    (ax : ∀ i, S.a i=r i*x i) (ay : ∀ i, S.b i=r i*y i)
    (mass : ∑ i,l i=1) (_xx : ∑ i,l i*x i^2=1/3) (xy : ∑ i,l i*x i*y i=0)
    (yy' : ∑ i,l i*y i^2=2/3) :
    let b : P := ((fun i => l i*r i^3,0),0)
    (∀ i, S.R b i=r i) ∧ S.N b=1 ∧ S.E b=MaxwellCusp.Spatial.cubicNull l r x ∧
      S.J b=MaxwellCusp.Spatial.quarticNull l r x-3*(MaxwellCusp.Spatial.cubicMixed l r x y)^2 := by
  let b : P := ((fun i => l i*r i^3,0),0)
  have Xb i : S.X b i=r i*x i := by simp [X,b,ax]
  have Yb i : S.Y b i=r i*y i := by simp [Y,b,ay]
  have Rb i : S.R b i=r i := by
    unfold R
    rw [Xb,Yb,show (r i*x i)^2+(r i*y i)^2=r i^2 by linear_combination (r i)^2*unit i,
      Real.sqrt_sq (hr i).le]
  have normalize (f g : Fin 3 → ℝ) (h : ∀ i, r i^3*f i=g i) :
      sum b f=∑ i,l i*g i := by
    apply Finset.sum_congr rfl; intro i _; dsimp [b]; rw [mul_assoc,h]
  have Nm : S.N b=1 := by
    unfold N
    rw [normalize _ (fun i => 3*y i^2-1) (by
      intro i; rw [Yb,Rb]; dsimp [yy]; field_simp [(hr i).ne'])]
    simp only [Fin.sum_univ_three] at mass yy' ⊢
    linear_combination 3*yy'-mass
  have Mz : S.M b=0 := by
    unfold M
    rw [normalize _ (fun i => 3*x i*y i) (by
      intro i; rw [Xb,Yb,Rb]; dsimp [hv]; field_simp [(hr i).ne']; ring)]
    simp only [Fin.sum_univ_three] at xy ⊢
    linear_combination 3*xy
  have kz : S.K b=0 := by simp [K,Mz]
  have pr i : S.proj b i=r i*x i := by simp [proj,kz,Xb]
  have cub : S.E b=MaxwellCusp.Spatial.cubicNull l r x := by
    unfold E MaxwellCusp.Spatial.cubicNull
    apply Finset.sum_congr rfl; intro i _
    dsimp only; rw [pr,Rb,kz]; dsimp [cc,b]; field_simp [(hr i).ne']; ring
  have vm : S.V b=MaxwellCusp.Spatial.cubicMixed l r x y := by
    unfold V MaxwellCusp.Spatial.cubicMixed
    apply Finset.sum_congr rfl; intro i _
    dsimp only; rw [pr,Rb,Yb,kz]; dsimp [cv,b]; field_simp [(hr i).ne']; ring
  refine ⟨Rb,Nm,cub,?_⟩
  change S.J b=_
  unfold J
  rw [Nm,div_one,vm]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  dsimp only; rw [pr,Rb,kz]; dsimp [qq,b]; field_simp [(hr i).ne']; ring

end MaxwellCausticExtremum.ForceSection.Sites

end
end
