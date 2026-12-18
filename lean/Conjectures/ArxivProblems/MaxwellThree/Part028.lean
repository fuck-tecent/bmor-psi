import Conjectures.ArxivProblems.MaxwellThree.Part027

section

namespace MaxwellCausticExtremum.Cusps

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev Triple := Fin 3 → ℝ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def pairSum (l : Triple) := l 0*l 1 + l 0*l 2 + l 1*l 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def prod (l : Triple) := l 0*l 1*l 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def pairRate (l d : Triple) :=
  d 0*(l 1+l 2)+d 1*(l 0+l 2)+d 2*(l 0+l 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def prodRate (l d : Triple) := d 0*l 1*l 2+l 0*d 1*l 2+l 0*l 1*d 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def fold (a b : ℝ) := 8*a^2*(a-1)+(27*a+8)*b

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def cuspJet (l d : Triple) (k : ℝ) : Prop :=
  let a := pairSum l
  let b := prod l
  let u := pairRate l d
  let v := prodRate l d
  l 0+l 1+l 2=1 ∧ d 0+d 1+d 2=0 ∧ (∃ i, d i ≠ 0) ∧ (∀ i, l i ≠ 0) ∧
    fold a b=0 ∧ (24*a^2-16*a+27*b)*u+(27*a+8)*v=0 ∧
    ∀ i, (2*(1-a)-5*l i)*d i-3*l i*u = k*l i*(1-a-l i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem determinant_numerator (l : Triple) (mass : l 0+l 1+l 2=1) :
    let a := pairSum l
    let r (i : Fin 3) := 1-a-l i
    27*prod l*(∑ i, l i*r i)-8*r 0*r 1*r 2 = fold a (prod l) := by
  simp only [prod,pairSum,fold,Fin.sum_univ_three]
  rw [show l 0 = 1-l 1-l 2 by linarith]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quadratic_zero (x y z A B C : ℝ) (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z)
    (a : A*x^2+B*x+C=0) (b : A*y^2+B*y+C=0) (c : A*z^2+B*z+C=0) :
    A=0 ∧ B=0 := by
  have h : (x-y)*(A*(x+y)+B)=0 := by linear_combination a-b
  have g : (x-z)*(A*(x+z)+B)=0 := by linear_combination a-c
  have d := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr nxy)
  have e := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr nxz)
  have f : A*(y-z)=0 := by linear_combination d-e
  have ha := (mul_eq_zero.mp f).resolve_right (sub_ne_zero.mpr nyz)
  exact ⟨ha,by simpa [ha] using d⟩

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem distinct_cusp (l d : Triple) (k : ℝ) (hj : cuspJet l d k)
    (distinct : Function.Injective l) :
    pairSum l = -(2/3) ∧ prod l = -(16/27) ∧
    ∀ i, (3*l i-2)*(9*l i^2-3*l i-8)=0 := by
  obtain ⟨mass,dm,dne,nz,hF,dF,hk⟩ := hj
  let a := pairSum l
  let b := prod l
  let u := pairRate l d
  let v := prodRate l d
  change 8*a^2*(a-1)+(27*a+8)*b=0 at hF
  change (24*a^2-16*a+27*b)*u+(27*a+8)*v=0 at dF
  have root (i : Fin 3) : l i^3-l i^2+a*l i-b=0 := by
    fin_cases i <;> dsimp [a,b,pairSum,prod] <;> rw [show l 0 = 1-l 1-l 2 by linarith] <;> ring
  have dr (i : Fin 3) : (3*l i^2-2*l i+a)*d i = v-l i*u := by
    have e : l 0 = 1-l 1-l 2 := by linarith
    have e' : d 0 = -d 1-d 2 := by linarith
    fin_cases i <;> dsimp [a,u,v,pairSum,pairRate,prodRate] <;> rw [e,e'] <;> ring
  have nr (i : Fin 3) : 3*l i^2-2*l i+a ≠ 0 := by
    have e : 3*l i^2-2*l i+a = (l i-l (i+1))*(l i-l (i+2)) := by
      fin_cases i <;> dsimp [a,pairSum] <;> rw [show l 0 = 1-l 1-l 2 by linarith] <;> ring
    rw [e]
    exact mul_ne_zero (sub_ne_zero.mpr (distinct.ne (by fin_cases i <;> decide)))
      (sub_ne_zero.mpr (distinct.ne (by fin_cases i <;> decide)))
  have nb : b ≠ 0 := mul_ne_zero (mul_ne_zero (nz 0) (nz 1)) (nz 2)
  have na : a ≠ 0 := by intro e; rw [e] at hF; exact nb (by linarith)
  have nden : 27*a+8 ≠ 0 := by
    intro e
    rw [e] at hF
    have ea : a= -(8/27) := by linarith
    rw [ea] at hF
    norm_num at hF
  have nu : u ≠ 0 := by
    intro e
    have ev : v=0 := by simpa [e,nden] using dF
    obtain ⟨i,hi⟩ := dne
    have := dr i
    simp [e,ev,nr i,hi] at this
  let A := 2*u-a*k
  let B := (-2*a^2+a+3*b)*k+(8*a-2)*u-5*v
  let C := (3*a-2)*b*k-9*b*u+(2-2*a)*v
  have q (i : Fin 3) : A*l i^2+B*l i+C=0 := by
    have he : (2*(1-a)-5*l i)*d i-3*l i*u=k*l i*(1-a-l i) := hk i
    dsimp [A,B,C]
    linear_combination (3*l i^2-2*l i+a)*he -
      (2*(1-a)-5*l i)*dr i - (3*l i*k+3*a*k-2*k-9*u)*root i
  obtain ⟨hA,hB⟩ := quadratic_zero _ _ _ _ _ _ (distinct.ne (by decide : (0:Fin 3) ≠ 1))
    (distinct.ne (by decide : (0:Fin 3) ≠ 2)) (distinct.ne (by decide : (1:Fin 3) ≠ 2)) (q 0) (q 1) (q 2)
  have eb : b = 8*a^2*(1-a)/(27*a+8) := (eq_div_iff nden).mpr (by linarith only [hF])
  dsimp [A] at hA
  dsimp [B] at hB
  have e : 1260*a^3*u*(3*a+2)=0 := by
    linear_combination a*(27*a+8)^2*hB+(27*a+8)^2*(-2*a^2+a+3*b)*hA+
      5*a*(27*a+8)*dF-(6*(27*a+8)+135*a)*u*hF
  have ha : a= -(2/3) := by
    have := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 na)) nu)
    linarith
  have hb : b= -(16/27) := by rw [eb,ha]; norm_num
  refine ⟨ha,hb,fun i => ?_⟩
  have he := root i
  rw [ha,hb] at he
  linear_combination 27*he

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem repeated_cusp (l d : Triple) (k : ℝ) (hj : cuspJet l d k) (i : Fin 3)
    (same : l (i+1) = l (i+2)) :
    6*l (i+1)^2-9*l (i+1)+2=0 := by
  obtain ⟨mass,dm,dne,nz,hF,dF,hk⟩ := hj
  let z := l (i+1)
  let w := d (i+1)+d (i+2)
  have li : l i=1-2*z := by fin_cases i <;> dsimp [z] at * <;> linarith
  have di : d i= -w := by fin_cases i <;> dsimp [w] <;> linarith
  have a : pairSum l=2*z-3*z^2 := by
    have e : pairSum l=l i*l (i+1)+l i*l (i+2)+l (i+1)*l (i+2) := by
      fin_cases i <;> dsimp [pairSum] <;> ring
    rw [e,li,← same]
    dsimp [z]
    ring
  have b : prod l=z^2*(1-2*z) := by
    have e : prod l=l i*l (i+1)*l (i+2) := by fin_cases i <;> dsimp [prod] <;> ring
    rw [e,li,← same]
    dsimp [z]
    ring
  have u : pairRate l d=(1-3*z)*w := by
    have e : pairRate l d = d i*(l (i+1)+l (i+2))+
        d (i+1)*(l i+l (i+2))+d (i+2)*(l i+l (i+1)) := by
      fin_cases i <;> dsimp [pairRate] <;> ring
    rw [e,li,di,← same]
    dsimp [z,w]
    ring
  have v : prodRate l d=z*(1-3*z)*w := by
    have e : prodRate l d = d i*l (i+1)*l (i+2)+l i*d (i+1)*l (i+2)+
        l i*l (i+1)*d (i+2) := by fin_cases i <;> dsimp [prodRate] <;> ring
    rw [e,li,di,← same]
    dsimp [z,w]
    ring
  rw [a,b] at hF
  unfold fold at hF
  rw [a,b,u,v] at dF
  have n : z ≠ 0 := nz _
  have n3 : 1-3*z ≠ 0 := by
    intro e
    have ez : z=1/3 := by linarith
    rw [ez] at hF
    norm_num at hF
  have p : -3*z^2*((6*z^2-9*z+2)*(12*z^2-15*z+4))=0 := by linear_combination hF
  have p' := (mul_eq_zero.mp p).resolve_left (by positivity)
  have g : (3*z*(72*z^3-141*z^2+75*z-8))*((1-3*z)*w)=0 := by linear_combination dF
  have ng : 72*z^3-141*z^2+75*z-8 ≠ 0 := by
    intro e
    have bad : (792:ℝ)=0 := by
      linear_combination -3*(1656*z^2-1707*z+61)*p' +
        3*(1656*z^3-3018*z^2+1329*z-94)*e
    norm_num at bad
  have ew := (mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) n) ng))).resolve_left n3
  have nd : d (i+1) ≠ d (i+2) := by
    intro de
    have dz : d (i+1)=0 := by change d (i+1)+d (i+2)=0 at ew; linarith
    obtain ⟨j,hj⟩ := dne
    rw [ew,neg_zero] at di
    fin_cases i <;> fin_cases j <;> dsimp at * <;> grind
  have j1 := hk (i+1)
  have j2 := hk (i+2)
  rw [← same] at j2
  have zero : (2*(1-pairSum l)-5*z)*(d (i+1)-d (i+2))=0 := by
    dsimp [z]
    linear_combination j1-j2
  have ez := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr nd)
  rw [a] at ez
  linarith

end MaxwellCausticExtremum.Cusps

namespace MaxwellCausticExtremum.Cusps

open Set

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def small := (9-Real.sqrt 33)/12
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def large := (9+Real.sqrt 33)/12
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def low := (1-Real.sqrt 33)/6
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def high := (1+Real.sqrt 33)/6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem root_bounds : 0 < small ∧ 2*small < 1 ∧ 1 < 2*large ∧ low < 0 ∧ 0 < high := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have s := Real.sqrt_nonneg 33
  dsimp [small,large,low,high]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem repeated_root {z : ℝ} (e : 6*z^2-9*z+2=0) : z = small ∨ z = large := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have eq : (12*z-9+Real.sqrt 33)*(12*z-9-Real.sqrt 33)=0 := by nlinarith
  rcases mul_eq_zero.mp eq with h|h
  · exact Or.inl (by dsimp [small]; linarith)
  · exact Or.inr (by dsimp [large]; linarith)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cubic_roots {z : ℝ} (e : (3*z-2)*(9*z^2-3*z-8)=0) :
    z = 2/3 ∨ z = low ∨ z = high := by
  rcases mul_eq_zero.mp e with h|h
  · exact Or.inl (by linarith)
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have eq : (6*z-1+Real.sqrt 33)*(6*z-1-Real.sqrt 33)=0 := by nlinarith
  rcases mul_eq_zero.mp eq with h|h
  · exact Or.inr (Or.inl (by dsimp [low]; linarith))
  · exact Or.inr (Or.inr (by dsimp [high]; linarith))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def tripleAt (i : Fin 3) (a b c : ℝ) : Triple :=
  fun j => if j=i then a else if j=i+1 then b else c

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem triple_eq (l : Triple) (i : Fin 3) {a b c : ℝ} (h : l i=a)
    (j : l (i+1)=b) (k : l (i+2)=c) : l=tripleAt i a b c := by
  funext n
  fin_cases i <;> fin_cases n <;> simp [tripleAt] at * <;> assumption

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chamber_cases {l d : Triple} {k : ℝ} (h : cuspJet l d k) :
    (∃ i, ∃ z ∈ ({small,large} : Set ℝ), l=tripleAt i (1-2*z) z z) ∨
    (Function.Injective l ∧ ∀ i, l i=2/3 ∨ l i=low ∨ l i=high) := by
  by_cases hd : Function.Injective l
  · exact Or.inr ⟨hd, fun i => cubic_roots ((distinct_cusp l d k h hd).2.2 i)⟩
  have ex : ∃ i : Fin 3, l (i+1)=l (i+2) := by
    by_contra! ne
    apply hd
    intro i j e
    have a := ne 0
    have b := ne 1
    have c := ne 2
    fin_cases i <;> fin_cases j <;> dsimp at * <;> grind
  obtain ⟨i,eq⟩ := ex
  have r := repeated_root (repeated_cusp l d k h i eq)
  have m := h.1
  refine Or.inl ⟨i,l (i+1),r,triple_eq l i ?_ rfl eq.symm⟩
  fin_cases i <;> dsimp at * <;> linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem range_bound (f : Fin 3 → Triple) : (range f).encard ≤ 3 := by
  rw [← image_univ]
  exact (encard_image_le f univ).trans (by simp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def candidates (l : Triple) := ∃ d k, cuspJet l d k

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem interior_cusp_bound :
    {l : Triple | candidates l ∧ ∀ i, 0 < l i}.encard ≤ 3 := by
  let f (i : Fin 3) := tripleAt i (1-2*small) small small
  apply le_trans (Set.encard_le_encard ?_) (range_bound f)
  rintro l ⟨⟨d,k,h⟩,hp⟩
  rcases chamber_cases h with ⟨i,z,hz,rfl⟩|⟨inj,roots⟩
  · rcases hz with rfl|rfl
    · exact ⟨i,rfl⟩
    · have := hp i
      simp [tripleAt] at this
      linarith [root_bounds.2.2.1]
  · have two (i : Fin 3) : l i=2/3 ∨ l i=high := by
      rcases roots i with e|e|e
      · exact Or.inl e
      · linarith [hp i,root_bounds.2.2.2.1]
      · exact Or.inr e
    have n01 := inj.ne (by decide : (0:Fin 3) ≠ 1)
    have n02 := inj.ne (by decide : (0:Fin 3) ≠ 2)
    have n12 := inj.ne (by decide : (1:Fin 3) ≠ 2)
    rcases two 0 with h0|h0 <;> rcases two 1 with h1|h1 <;> rcases two 2 with h2|h2 <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem edge_cusp_bound (e : Fin 3) :
    {l : Triple | candidates l ∧ l e < 0 ∧ 0 < l (e+1) ∧ 0 < l (e+2)}.encard ≤ 3 := by
  let f : Fin 3 → Triple := ![tripleAt e (1-2*large) large large,
    tripleAt e low (2/3) high,tripleAt e low high (2/3)]
  apply le_trans (Set.encard_le_encard ?_) (range_bound f)
  rintro l ⟨⟨d,k,h⟩,hn,hp,hq⟩
  rcases chamber_cases h with ⟨i,z,hz,rfl⟩|⟨inj,roots⟩
  · rcases hz with rfl|rfl
    · dsimp [tripleAt] at hn
      split at hn
      · linarith [root_bounds.2.1]
      · split at hn <;> linarith [root_bounds.1]
    · have hi : e=i := by
        by_contra ne
        simp [tripleAt,ne] at hn
        linarith [root_bounds.2.2.1]
      subst i
      exact ⟨0,rfl⟩
  · have hlow : l e=low := by
      rcases roots e with h|h|h
      · linarith
      · exact h
      · linarith [root_bounds.2.2.2.2]
    have two (i : Fin 3) (pos : 0 < l i) : l i=2/3 ∨ l i=high := by
      rcases roots i with h|h|h
      · exact Or.inl h
      · linarith [root_bounds.2.2.2.1]
      · exact Or.inr h
    have ne := inj.ne (show e+1 ≠ e+2 by fin_cases e <;> decide)
    rcases two _ hp with a|a <;> rcases two _ hq with b|b
    · exact (ne (a.trans b.symm)).elim
    · exact ⟨1,(triple_eq l e hlow a b).symm⟩
    · exact ⟨2,(triple_eq l e hlow a b).symm⟩
    · exact (ne (a.trans b.symm)).elim

end MaxwellCausticExtremum.Cusps

namespace MaxwellCausticExtremum.Cusps

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def logCharge (l : Triple) (i : Fin 3) :=
  Real.log (l i)+(3/2)*Real.log (1-pairSum l-l i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_deriv {f : ℝ → Triple} {d : Triple} {t : ℝ}
    (df : ∀ i, HasDerivAt (fun z => f z i) (d i) t) :
    HasDerivAt (fun z => pairSum (f z)) (pairRate (f t) d) t := by
  convert! (((df 0).mul (df 1)).add ((df 0).mul (df 2))).add ((df 1).mul (df 2)) using 1
  dsimp [pairRate]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem prod_deriv {f : ℝ → Triple} {d : Triple} {t : ℝ}
    (df : ∀ i, HasDerivAt (fun z => f z i) (d i) t) :
    HasDerivAt (fun z => prod (f z)) (prodRate (f t) d) t := by
  convert! (((df 0).mul (df 1)).mul (df 2)) using 1
  dsimp [prodRate]
  ring

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem candidate_of_stationary {f : ℝ → Triple} {d : Triple} {t : ℝ}
    (df : ∀ i, HasDerivAt (fun z => f z i) (d i) t) (reg : ∃ i, d i ≠ 0)
    (mass : ∀ z, f z 0+f z 1+f z 2=1) (nz : ∀ i, f t i ≠ 0)
    (rad : ∀ i, 1-pairSum (f t)-f t i ≠ 0)
    (critical : ∀ z, fold (pairSum (f z)) (prod (f z)) = 0)
    (stationary : ∀ i, HasDerivAt (fun z => logCharge (f z) i-logCharge (f z) 0) 0 t) :
    candidates (f t) := by
  have ds := pair_deriv df
  have dp := prod_deriv df
  have m := ((df 0).add (df 1)).add (df 2)
  have dm : d 0+d 1+d 2=0 := m.unique (by
    change HasDerivAt (fun z => f z 0+f z 1+f z 2) 0 t
    simpa only [mass] using (hasDerivAt_const t (1:ℝ)))
  have fld := ((((ds.pow 2).const_mul 8).mul (ds.sub_const 1)).add (((ds.const_mul 27).add_const 8).mul dp))
  have zero : HasDerivAt (fun z => fold (pairSum (f z)) (prod (f z))) 0 t := by
    simpa only [critical] using (hasDerivAt_const t (0:ℝ))
  have balance := fld.unique zero
  let a := pairSum (f t)
  let u := pairRate (f t) d
  let speed (i : Fin 3) := d i/f t i+(3/2)*((-u-d i)/(1-a-f t i))
  have charge (i : Fin 3) : HasDerivAt (fun z => logCharge (f z) i) (speed i) t :=
    ((df i).log (nz i)).add (((((ds.const_sub 1).sub (df i)).log (rad i))).const_mul _)
  refine ⟨d,2*speed 0,mass t,dm,reg,nz,critical t,?_,?_⟩
  · simp only [Pi.pow_apply] at balance
    linear_combination balance
  · intro i
    have same := ((charge i).sub (charge 0)).unique (stationary i)
    rw [← sub_eq_zero.mp same]
    dsimp [speed,u,a]
    field_simp [nz i,rad i]
    ring

end MaxwellCausticExtremum.Cusps

namespace MaxwellCausticExtremum.Cusps

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem equilateral_radii (h : ℝ) (hh : h^2=3/4) (l : Triple)
    (mass : l 0+l 1+l 2=1) (i : Fin 3) :
    let X := l 1+l 2/2
    let Y := h*l 2
    (X-(![0,1,1/2] : Triple) i)^2+(Y-(![0,0,h] : Triple) i)^2 =
      1-pairSum l-l i := by
  fin_cases i <;> dsimp [pairSum] <;> rw [show l 0 = 1-l 1-l 2 by linarith]
  · linear_combination (l 2)^2*hh
  · linear_combination (l 2)^2*hh
  · linear_combination (l 2-1)^2*hh

end MaxwellCausticExtremum.Cusps

end
