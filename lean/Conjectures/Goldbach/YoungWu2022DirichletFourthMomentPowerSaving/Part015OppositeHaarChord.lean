import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.NumberTheory.LSeries.Dirichlet
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow
import Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation.KloostermanBounds
import Conjectures.Goldbach.ShparlinskiKswx2023IncompleteBilinearKloosterman
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Conjectures.Goldbach.ExploreBezoutReciprocityAdditivePhaseIdentity
import Conjectures.Goldbach.BlueKloostermanModulationV2
import Conjectures.Goldbach.Voronoi1904DirichletDivisorOneThirdBound
import Mathlib.Analysis.Calculus.BumpFunction.Normed

-- OppositeHaarChord
section
open Real MeasureTheory
open scoped Classical
namespace YoungWu

noncomputable def hurwitzPrimitiveOrbitChord (T x h a b:ℝ):ℝ :=
  (∑ n∈Finset.Ioc ⌊T*x*a+h⌋₊ ⌊T*x*b+h⌋₊,(n.totient:ℝ)/n)/(T*x)

private theorem count_difference {u v:ℝ} (uv:u≤v):
    (∑n∈Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,(n.totient:ℝ)/n)=
      hurwitzTotientCount ⌊v⌋₊-hurwitzTotientCount ⌊u⌋₊:=by
  have q:=Finset.sum_Ioc_consecutive (fun n:ℕ=>(n.totient:ℝ)/n) (Nat.zero_le ⌊u⌋₊) (Nat.floor_mono uv)
  simp only [←Finset.Icc_add_one_left_eq_Ioc,Nat.zero_add] at q ⊢
  unfold hurwitzTotientCount;linarith only [q]

theorem hurwitz_primitive_orbit_chord_eq {T x h a b:ℝ} (tp:0<T) (xp:0<x) (ab:a≤b) :
    hurwitzPrimitiveOrbitChord T x h a b-(6/π^2)*(b-a)=
      (hurwitzTotientDiscrepancy (T*x*b+h)-hurwitzTotientDiscrepancy (T*x*a+h))/(T*x):=by
  unfold hurwitzPrimitiveOrbitChord hurwitzTotientDiscrepancy
  rw [count_difference (add_le_add (mul_le_mul_of_nonneg_left ab (mul_pos tp xp).le) (le_refl h))]
  field_simp;ring

theorem hurwitz_primitive_orbit_chord_box {K T x h a b:ℝ} (k1:1≤K) (large:2*K^2≤T)
    (x0:1/K≤x) (x1:x≤K) (a0:1/K≤a) (ab:a≤b) (b1:b≤K) (shear:|h|≤K^2/T) :
    1≤T*x*a+h ∧ T*x*b+h≤2*T*K^2 ∧
    |hurwitzPrimitiveOrbitChord T x h a b-(6/π^2)*(b-a)|≤
      K*(6+2*log (2*T*K^2))/T:=by
  have kp:=zero_lt_one.trans_le k1
  have k2:1≤K^2:=one_le_pow₀ k1
  have t1:1≤T:=by linarith only [large,k2]
  have tp:=zero_lt_one.trans_le t1
  have xp:0<x:=(by positivity : 0<1/K).trans_le x0
  have ap:0<a:=(by positivity : 0<1/K).trans_le a0
  have low:2≤T*x*a:=by
    have q:=mul_le_mul (mul_le_mul large x0 (by positivity) tp.le) a0 (by positivity) (mul_pos tp xp).le
    have id:2*K^2*(1/K)*(1/K)=2:=by field_simp
    rwa [id] at q
  have ss:|h|≤1:=shear.trans ((div_le_one tp).mpr (by linarith only [large,k2]))
  have u:1≤T*x*a+h:=by linarith only [low,(abs_le.mp ss).1]
  have uv:T*x*a+h≤T*x*b+h:=add_le_add (mul_le_mul_of_nonneg_left ab (mul_pos tp xp).le) (le_refl h)
  have vb:T*x*b+h≤2*T*K^2:=by
    have q:=mul_le_mul (mul_le_mul_of_nonneg_left x1 tp.le) b1 (ap.trans_le ab).le (mul_pos tp kp).le
    have v:=one_le_mul_of_one_le_of_one_le t1 k2
    nlinarith only [q,(abs_le.mp ss).2,v]
  have tlog:=log_nonneg (u.trans (uv.trans vb))
  let D:=6+2*log (2*T*K^2)
  have d0:0≤D:=by dsimp [D];linarith
  have dif:|hurwitzTotientDiscrepancy (T*x*b+h)-hurwitzTotientDiscrepancy (T*x*a+h)|≤D:=by
    apply (abs_sub ..).trans
    have q:=hurwitz_totient_large (u.trans uv)
    have q':=hurwitz_totient_large u
    have l:=log_le_log (zero_lt_one.trans_le (u.trans uv)) vb
    have l':=log_le_log (zero_lt_one.trans_le u) (uv.trans vb)
    dsimp only [D];linarith only [q,q',l,l']
  refine ⟨u,vb,?_⟩;rw [hurwitz_primitive_orbit_chord_eq tp xp ab,abs_div,abs_of_pos (mul_pos tp xp)]
  apply (div_le_div_of_nonneg_right dif (mul_pos tp xp).le).trans
  rw [div_le_div_iff₀ (mul_pos tp xp) tp]
  have w:1≤K*x:=by simpa only [one_div,mul_inv_cancel₀ kp.ne'] using mul_le_mul_of_nonneg_left x0 kp.le
  nlinarith only [mul_le_mul_of_nonneg_left w (mul_nonneg d0 tp.le)]

end YoungWu
end

-- PrimitiveOrbitNormal
section
open Finset Matrix
open scoped MatrixGroups
namespace YoungWu

def HurwitzPrimitiveOrbitCoordinates (n r:ℤ) (x y e:ℤ×ℤ):Prop :=
  x.1*e.2-x.2*e.1=1 ∧ y.1=r*x.1+n*e.1 ∧ y.2=r*x.2+n*e.2

private theorem raw_orbit {n:ℤ} {x y:ℤ×ℤ} (hx:IsCoprime x.1 x.2) (hd:x.1*y.2-x.2*y.1=n):
    ∃t:ℤ,∃e:ℤ×ℤ,HurwitzPrimitiveOrbitCoordinates n t x y e:=by
  obtain ⟨u,v,bz⟩:=hx
  refine ⟨u*y.1+v*y.2,(-v,u),?_,?_,?_⟩
  · dsimp;linear_combination bz
  · dsimp;rw [←hd];linear_combination -y.1*bz
  · dsimp;rw [←hd];linear_combination -y.2*bz

private theorem primitive_label {n r:ℤ} {x y e:ℤ×ℤ} (hy:IsCoprime y.1 y.2) (C:HurwitzPrimitiveOrbitCoordinates n r x y e):
    IsCoprime r n:=by
  obtain ⟨u,v,bz⟩:=hy
  refine ⟨u*x.1+v*x.2,u*e.1+v*e.2,?_⟩
  rw [C.2.1,C.2.2] at bz
  linear_combination bz

theorem hurwitz_primitive_orbit_normal {n:ℤ} (np:0<n) {x y:ℤ×ℤ} (hx:IsCoprime x.1 x.2)
    (hy:IsCoprime y.1 y.2) (hd:x.1*y.2-x.2*y.1=n):
    ∃!z:ℤ×(ℤ×ℤ),0≤z.1 ∧ z.1<n ∧ IsCoprime z.1 n ∧ HurwitzPrimitiveOrbitCoordinates n z.1 x y z.2:=by
  obtain ⟨t,e,h⟩:=raw_orbit hx hd
  let r:=t % n;let q:=t/n
  let f:ℤ×ℤ:=(e.1+q*x.1,e.2+q*x.2)
  have div:r+n*q=t:=Int.emod_add_mul_ediv ..
  have P:HurwitzPrimitiveOrbitCoordinates n r x y f:=by
    refine ⟨?_,?_,?_⟩
    · dsimp only [f];linear_combination h.1
    · dsimp only [f];linear_combination h.2.1-x.1*div
    · dsimp only [f];linear_combination h.2.2-x.2*div
  have r0:0≤r:=Int.emod_nonneg _ np.ne'
  have rn:r<n:=Int.emod_lt_of_pos _ np
  refine ⟨(r,f),⟨r0,rn,primitive_label hy P,P⟩,?_⟩
  rintro ⟨s,g⟩ ⟨s0,sn,_,Q⟩
  change 0 ≤ s at s0;change s<n at sn
  change HurwitzPrimitiveOrbitCoordinates n s x y g at Q
  have eql (z:ℤ) (w:ℤ×ℤ) (a:HurwitzPrimitiveOrbitCoordinates n z x y w):
      f.2*y.1-f.1*y.2=z+n*(f.2*w.1-f.1*w.2):=by
    rw [a.2.1,a.2.2];linear_combination z*P.1
  have fst:s=r:=by
    have b:=congrArg (fun w:ℤ=>w % n) ((eql s g Q).symm.trans (eql r f P))
    change (s+n*(f.2*g.1-f.1*g.2)) % n=(r+n*(f.2*f.1-f.1*f.2)) % n at b
    simpa only [Int.add_mul_emod_self_left,Int.emod_eq_of_lt s0 sn,Int.emod_eq_of_lt r0 rn] using b
  subst s
  have f1:g.1=f.1:=mul_left_cancel₀ np.ne' (show n*g.1=n*f.1 by linarith only [Q.2.1,P.2.1])
  have f2:g.2=f.2:=mul_left_cancel₀ np.ne' (show n*g.2=n*f.2 by linarith only [Q.2.2,P.2.2])
  exact congrArg (fun v:ℤ×ℤ=>(r,v)) (Prod.ext f1 f2)

theorem hurwitz_primitive_orbit_card (n:ℕ):
    ((range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ))).card=n.totient:=by
  rw [Nat.totient_eq_card_coprime];apply congrArg Finset.card
  ext r;simp only [mem_filter,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm]

theorem hurwitz_primitive_orbit_collinear {x y:ℤ×ℤ} (hx:IsCoprime x.1 x.2) (hy:IsCoprime y.1 y.2)
    (hd:x.1*y.2-x.2*y.1=0):y=x ∨ y=-x:=by
  obtain ⟨t,e,P⟩:=raw_orbit hx hd
  have h:=primitive_label hy P
  have abs:Int.natAbs t=1:=by simpa only [Int.isCoprime_iff_gcd_eq_one,Int.gcd_zero] using h
  have eq: t=1 ∨ t= -1:=by omega
  rcases eq with rfl|rfl
  · exact Or.inl (Prod.ext (by simpa using P.2.1) (by simpa using P.2.2))
  · exact Or.inr (Prod.ext (by simpa using P.2.1) (by simpa using P.2.2))

end YoungWu
end

-- TotientDirichlet
section
open Finset Complex Real Filter MeasureTheory Set
open scoped Topology
namespace YoungWu

theorem hurwitz_totient_dirichlet {z:ℂ} (hp:1<z.re) :
    LSeries (fun n:ℕ=>(n.totient:ℂ)/n) z=riemannZeta z/riemannZeta (1+z) := by
  let f (n:ℕ):=(ArithmeticFunction.moebius n:ℂ)/(n:ℂ)
  let μ (n:ℕ):=(ArithmeticFunction.moebius n:ℂ)
  have zh : 1<(1+z).re:=by simp only [Complex.add_re,Complex.one_re];linarith
  have tz : LSeries.term f z=LSeries.term μ (1+z) := by
    funext n
    by_cases nn:n=0
    · simp [nn]
    · have cn : (n:ℂ)≠0:=Nat.cast_ne_zero.mpr nn
      rw [LSeries.term_of_ne_zero nn,LSeries.term_of_ne_zero nn,Complex.cpow_add _ _ cn,Complex.cpow_one]
      dsimp only [f,μ];ring
  have fm : LSeriesSummable f z:=by
    change Summable (LSeries.term f z)
    rw [tz];exact ArithmeticFunction.LSeriesSummable_moebius_iff.mpr zh
  have series : LSeries f z=(riemannZeta (1+z))⁻¹ := by
    change (∑' n,LSeries.term f z n)=_
    rw [tz];change LSeries μ (1+z)=_
    have e:=LSeries_one_mul_Lseries_moebius zh
    rw [LSeries_one_eq_riemannZeta zh] at e
    rw [←one_div,eq_div_iff (riemannZeta_ne_zero_of_one_lt_re zh),mul_comm];exact e
  have conv : LSeries.convolution f (1:ℕ→ℂ)=(fun n:ℕ=>(n.totient:ℂ)/n) := by
    funext n;rcases Nat.eq_zero_or_pos n with rfl|np
    · simp
    rw [LSeries.convolution_def]
    change (∑q∈n.divisorsAntidiagonal,f q.1*(1:ℕ→ℂ) q.2)=_
    rw [Nat.sum_divisorsAntidiagonal (fun d j=>f d*(1:ℕ→ℂ) j)]
    simp only [Pi.one_apply,mul_one]
    have t:=congrArg Complex.ofReal (hurwitz_totient_moebius_fraction np)
    simpa only [Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast,f] using t
  rw [←conv,LSeries_convolution' fm (LSeriesSummable_one_iff.mpr hp),series,LSeries_one_eq_riemannZeta hp];ring

theorem hurwitz_totient_count_integral {z:ℂ} (hp:1<z.re) :
    riemannZeta z/riemannZeta (1+z)=z*(∫ t in Set.Ioi (1:ℝ),(hurwitzTotientCount ⌊t⌋₊:ℂ)*(t:ℂ)^(-(z+1))) := by
  let f (n:ℕ):=(n.totient:ℝ)/n
  have nn (n:ℕ) : 0≤f n:=by dsimp [f];positivity
  have bd (n:ℕ) : f n≤1 := by
    rcases Nat.eq_zero_or_pos n with rfl|np
    · simp [f]
    · apply (div_le_one (Nat.cast_pos.mpr np)).mpr;exact_mod_cast Nat.totient_le n
  have g (n:ℕ) : hurwitzTotientCount n≤n:=by
    apply (sum_le_sum (s:=Finset.Icc 1 n) (f:=f) (g:=fun _=>1) (fun m _=>bd m)).trans
    simp
  have hO : (fun n:ℕ=>∑k∈Finset.Icc 1 n,f k)=O[atTop] fun n:ℕ=>(n:ℝ)^(1:ℝ):=by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with n
    simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun i _=>nn i)),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),one_mul]
    exact g n
  have e:=LSeries_eq_mul_integral_of_nonneg f (r:=1) zero_le_one hp hO nn
  have v (n:ℕ) : (f n:ℂ)=(n.totient:ℂ)/n:=by simp [f]
  simp_rw [v] at e
  rw [←hurwitz_totient_dirichlet hp,e]
  congr 2;funext t
  simp [hurwitzTotientCount]

end YoungWu
end

-- AveragedShift
section
open Finset Complex
open scoped ContDiff
namespace YoungWu

private lemma est_swap {q : ℕ} [NeZero q] (a b : ZMod q) :
    estKloosterman a b=estKloosterman b a := by
  unfold estKloosterman
  refine sum_bij' (fun u _ => u⁻¹) (fun u _ => u⁻¹) (by simp) (by simp) (by simp) (by simp) ?_
  intro u _; simp [add_comm]

private lemma est_move_unit {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (a b : ZMod q) :
    estKloosterman ((u:ZMod q)*a) b=estKloosterman a ((u:ZMod q)*b) := by
  unfold estKloosterman
  refine sum_bij' (fun v _ => u*v) (fun v _ => u⁻¹*v) (by simp) (by simp)
    (by intro v _; simp) (by intro v _; simp) ?_
  intro v _; congr 1
  simp only [Units.val_mul,mul_inv_rev]
  rw [show (u:ZMod q)*b*(↑v⁻¹*↑u⁻¹)=(↑u⁻¹*(u:ZMod q))*(b*↑v⁻¹) by ring]
  simp; ring

open Set MeasureTheory
open scoped FourierTransform SchwartzMap

end YoungWu
end

-- HardPrimeBandBilinear
section
open Complex Finset Fkm2014Kl
namespace YoungWu

theorem hard_fkm_actual_trace {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    normKl p x=((Real.sqrt (p:ℝ):ℝ):ℂ)⁻¹*estKloosterman 1 x := by
  unfold normKl;congr 1
  rw [show estKloosterman (1:ZMod p) x=estKloosterman x 1 from YoungWu.est_swap ..]
  unfold Kl estKloosterman
  simp only [one_mul,Units.val_inv_eq_inv_val]
  rw [←sum_subtype_eq_sum_filter]
  have W : Finset.subtype (fun y : ZMod p => y≠0) univ=univ := by ext;simp
  rw [W]
  exact (Equiv.sum_comp (unitsEquivNeZero (G₀:=ZMod p)) (fun y => ZMod.stdAddChar (x*(y:ZMod p)+(y:ZMod p)⁻¹))).symm

noncomputable def hardThreeProduct (Y Z N : ℕ) (y z n : ℕ→ℂ) : ℕ→ℂ :=
  oppositeProductWeight (Y*Z) N (fun t q => oppositeProductWeight Y Z (fun j k => y j*z k) t*n q)

theorem hard_three_product_collect (Y Z N : ℕ) (y z n F : ℕ→ℂ) :
    (∑ q∈Icc 1 N,∑ j∈Icc 1 Y,∑ k∈Icc 1 Z,(y j*z k)*(n q*F (j*k*q)))=
      ∑ t∈Icc 1 (Y*Z*N),hardThreeProduct Y Z N y z n t*F t := by
  let w := oppositeProductWeight Y Z (fun j k => y j*z k)
  have row (q : ℕ) : (∑ j∈Icc 1 Y,∑ k∈Icc 1 Z,(y j*z k)*(n q*F (j*k*q)))=
      ∑ t∈Icc 1 (Y*Z),w t*(n q*F (t*q)) :=
    opposite_product_sum Y Z (fun j k => y j*z k) (fun t => n q*F (t*q))
  simp_rw [row];rw [sum_comm];simp_rw [←mul_assoc]
  exact opposite_product_sum (Y*Z) N (fun t q => w t*n q) F

end YoungWu
end

-- FourShortFkm
section
open Finset Fkm2014Kl Real
namespace YoungWu

private def foldBand (p N : ℕ) := Ico 0 (min p (N+1))

private noncomputable def foldedWeight (p N : ℕ) (b : ℕ→ℂ) (v : ℕ) :=
  ∑ n∈(Icc 1 N).filter (fun n=>n % p=v),b n

private theorem fold_weight_bound {p N : ℕ} {b : ℕ→ℂ} {E : ℝ} (e0 : 0≤E)
    (hb : ∀ n∈Icc 1 N,‖b n‖≤E) (v : ℕ) : ‖foldedWeight p N b v‖≤((N/p+1:ℕ):ℝ)*E := by
  let S := (Icc 1 N).filter (fun n=>n % p=v)
  have c : S.card≤N/p+1 := by
    calc
      _ ≤ (range (N/p+1)).card := by
        apply card_le_card_of_injOn (fun n=>n/p)
        · intro n hn;exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
        · intro n nn k kk e
          change n/p=k/p at e
          have r : n % p=k % p := (mem_filter.mp nn).2.trans (mem_filter.mp kk).2.symm
          calc
            n=n % p+p*(n/p) := (Nat.mod_add_div ..).symm
            _=k % p+p*(k/p) := by rw [r,e]
            _=k := Nat.mod_add_div ..
      _ = _ := card_range _
  calc
    _ ≤ ∑ n∈S,‖b n‖ := norm_sum_le ..
    _ ≤ ∑ _∈S,E := sum_le_sum (fun n hn=>hb n (mem_filter.mp hn).1)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) e0

private theorem fold_period {p : ℕ} [NeZero p] (N : ℕ) (b : ℕ→ℂ) (f : ZMod p→ℂ) :
    (∑ n∈Icc 1 N,b n*f n)=∑ v∈foldBand p N,foldedWeight p N b v*f v := by
  have maps (n : ℕ) (hn : n∈Icc 1 N) : n % p∈foldBand p N :=
    mem_Ico.mpr ⟨Nat.zero_le _,lt_min (Nat.mod_lt _ (NeZero.pos p))
      ((Nat.mod_le ..).trans_lt (Nat.lt_succ_of_le (mem_Icc.mp hn).2))⟩
  rw [←sum_fiberwise_of_maps_to maps (fun n=>b n*f n)]
  apply sum_congr rfl;intro v _
  dsimp only [foldedWeight];rw [sum_mul]
  apply sum_congr rfl;intro n hn
  congr 2
  exact (ZMod.natCast_mod n p).symm.trans (congrArg (fun x:ℕ=>(x:ZMod p)) (mem_filter.mp hn).2)

theorem hurwitz_folded_fkm {p M N : ℕ} [Fact p.Prime] (mp : M<p) (a : ZMod p) (an : a≠0)
    (f g : ℕ→ℂ) (hf : ∀ k∈Icc 1 M,‖f k‖≤1) {E : ℝ} (ep : 0<E) (hg : ∀ k∈Icc 1 N,‖g k‖≤E) :
    let J:=min p (N+1)
    ‖∑ m∈Icc 1 M,f m*(∑ n∈Icc 1 N,g n*normKl p (a*(m:ZMod p)*(n:ZMod p)))‖≤
      (((N/p+1:ℕ):ℝ)*E)*(2*sqrt (M:ℝ)*J+2*(M:ℝ)*sqrt (J:ℝ)*(p:ℝ)^((1:ℝ)/4)*sqrt (3+2*log p)) := by
  intro J
  let W:=((N/p+1:ℕ):ℝ)*E
  have wp : 0<W := by dsimp only [W];positivity
  have h := type_II_rect_bound an (Icc 1 M) (fun m hm=>⟨(mem_Icc.mp hm).1,((mem_Icc.mp hm).2.trans_lt mp)⟩)
    0 J (min_le_left ..) f (fun n=>foldedWeight p N g n/(W:ℂ)) hf (fun n _=>by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp,div_le_one wp]
      exact fold_weight_bound ep.le hg n)
  have c : (Icc 1 M).card=M := by simp
  have j : (Ico 0 J).card=J := by simp
  rw [c,j] at h
  have eq (m : ℕ) := fold_period N g (fun n : ZMod p=>normKl p (a*(m:ZMod p)*n))
  simp_rw [eq]
  have wn : (W:ℂ)≠0 := Complex.ofReal_ne_zero.mpr wp.ne'
  calc
    _ = ‖(W:ℂ)*(∑ m∈Icc 1 M,f m*(∑ n∈Ico 0 J,(foldedWeight p N g n/(W:ℂ))*normKl p (a*(m:ZMod p)*(n:ZMod p))))‖ := by
      congr 1;rw [mul_sum];apply sum_congr rfl;intro m _
      rw [mul_left_comm (W:ℂ)];congr 1
      rw [mul_sum]
      apply sum_congr rfl;intro n _;field_simp
    _ ≤ _ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp];exact mul_le_mul_of_nonneg_left h wp.le

theorem hurwitz_four_short_fkm {ε : ℝ} (he : 0<ε) : ∃ C : ℝ,0<C ∧ ∀ (p M U R S : ℕ) [Fact p.Prime],
    M<p → U≤p → R≤p → S≤p → ∀ a : ZMod p,a≠0 → ∀ f g v w : ℕ→ℂ,
    (∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    (∀ k∈Icc 1 R,‖v k‖≤1) → (∀ k∈Icc 1 S,‖w k‖≤1) →
    let N:=R*S*U
    let J:=min p (N+1)
    ‖∑ m∈Icc 1 M,f m*(∑ u∈Icc 1 U,∑ r∈Icc 1 R,∑ s∈Icc 1 S,(v r*w s)*(g u*
      normKl p (a*(m:ZMod p)*((r*s*u:ℕ):ZMod p))))‖≤
    (((N/p+1:ℕ):ℝ)*(C*(p:ℝ)^ε))*(2*sqrt (M:ℝ)*J+2*(M:ℝ)*sqrt (J:ℝ)*(p:ℝ)^((1:ℝ)/4)*sqrt (3+2*log p)) := by
  obtain ⟨D,dp,tau⟩:=QuarticEqualGapDivisors.card_divisors_le_rpow (by positivity : 0<ε/6)
  refine ⟨D^2,by positivity,fun p M U R S _ mp up rp sp a an f g v w fb gb vb wb =>?_⟩
  intro N J
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have ub : R*S≤p^3 := by
    calc
      _ ≤ p*p := Nat.mul_le_mul rp sp
      _ ≤ _ := by rw [pow_succ,pow_two];exact Nat.le_mul_of_pos_right _ (Fact.out : Nat.Prime p).pos
  have NB : N≤p^3 := by dsimp only [N];rw [pow_succ,pow_two];exact Nat.mul_le_mul (Nat.mul_le_mul rp sp) up
  let B:=D*(p:ℝ)^(ε/2)
  have bp : 0<B := mul_pos dp (rpow_pos_of_pos p0 _)
  have divs {n : ℕ} (hn : 0<n) (hb : n≤p^3) : (n.divisors.card:ℝ)≤B := by
    apply (tau n hn.ne').trans
    apply mul_le_mul_of_nonneg_left _ dp.le
    calc
      _ ≤ ((p:ℝ)^3)^(ε/6) := rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hb) (by positivity)
      _ = _ := by rw [←rpow_natCast_mul p0.le];congr 1;push_cast;ring
  let G:=hardThreeProduct R S U v w g
  have Gbound (n : ℕ) (hn : n∈Icc 1 N) : ‖G n‖≤B*B := by
    apply (opposite_product_weight_bound (R*S) U _ bp.le (fun t ht u hu=>by
      rw [norm_mul];apply (mul_le_mul_of_nonneg_right (opposite_product_weight_bound R S _ zero_le_one
        (fun r hr s hs=>by rw [norm_mul];simpa using mul_le_mul (vb r hr) (wb s hs) (norm_nonneg _) zero_le_one) t) (norm_nonneg _)).trans
      rw [mul_one];exact (mul_le_mul (divs (mem_Icc.mp ht).1 ((mem_Icc.mp ht).2.trans ub)) (gb u hu) (norm_nonneg _) bp.le).trans_eq (mul_one _))
      n).trans (mul_le_mul_of_nonneg_right (divs (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans NB)) bp.le)
  have eq : B*B=D^2*(p:ℝ)^ε := by calc
    _ = D^2*((p:ℝ)^(ε/2)*(p:ℝ)^(ε/2)) := by dsimp only [B];ring
    _ = _ := by rw [←rpow_add p0,show ε/2+ε/2=ε by ring]
  have collect (m : ℕ) := hard_three_product_collect R S U v w g (fun n=>normKl p (a*(m:ZMod p)*(n:ZMod p)))
  simp_rw [collect]
  apply hurwitz_folded_fkm mp a an _ _ fb (mul_pos (sq_pos_of_pos dp) (rpow_pos_of_pos p0 _))
  intro n hn;exact (Gbound n hn).trans_eq eq

end YoungWu
end

-- FkmPacketGeometry
section
open Real Finset
namespace YoungWu

set_option maxHeartbeats 900000 in
private theorem folding_cost {p N : ℕ} (pp : 0<p) (np : 0<N) :
    let n:ℝ:=N
    let P:ℝ:=p
    let J:ℝ:=((min p (N+1):ℕ):ℝ)
    let W:ℝ:=(N/p+1:ℕ)
    W*J ≤ 2*n ∧ W*sqrt J ≤ 2*sqrt n+2*n/sqrt P := by
  intro n P J W
  have p0 : 0<P := Nat.cast_pos.mpr pp
  have n0 : 0<n := Nat.cast_pos.mpr np
  have n1 : 1 ≤ n := by change (1:ℝ) ≤ (N:ℝ);exact_mod_cast (show 1 ≤ N by omega)
  by_cases lt : N<p
  · have e : W=1 := by simp only [W,Nat.div_eq_of_lt lt,zero_add,Nat.cast_one]
    have j : J ≤ 2*n := by
      calc
        J ≤ ((N+1:ℕ):ℝ) := Nat.cast_le.mpr (min_le_right ..)
        _ ≤ _ := by push_cast;change (N:ℝ)+1≤2*(N:ℝ);linarith
    rw [e,one_mul,one_mul]
    refine ⟨j,?_⟩
    have a : sqrt J ≤ 2*sqrt n := by
      apply (sqrt_le_iff).mpr ⟨by positivity,?_⟩
      rw [mul_pow,sq_sqrt n0.le];linarith
    exact a.trans (le_add_of_nonneg_right (by positivity))
  · have big : p ≤ N := by omega
    have w : W ≤ 2*n/P := by
      have t : ((N/p:ℕ):ℝ) ≤ n/P := by
        change ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p
        apply (le_div_iff₀ p0).mpr
        change ((N/p:ℕ):ℝ)*(p:ℝ)≤(N:ℝ)
        exact_mod_cast Nat.div_mul_le_self N p
      have one : 1 ≤ n/P := (one_le_div p0).mpr (Nat.cast_le.mpr big)
      dsimp only [W];push_cast;linear_combination t+one
    have Jb : J ≤ P := Nat.cast_le.mpr (min_le_left ..)
    have Wb : 0 ≤ W := Nat.cast_nonneg _
    constructor
    · exact (mul_le_mul w Jb (Nat.cast_nonneg _) (by positivity)).trans_eq (by field_simp [p0.ne'])
    · apply (mul_le_mul w (sqrt_le_sqrt Jb) (sqrt_nonneg _) (by positivity)).trans
      have e : 2*n/P*sqrt P=2*n/sqrt P := by
        have sp := sqrt_pos.mpr p0
        field_simp [sp.ne',p0.ne'];simp [sq_sqrt p0.le]
      rw [e];exact le_add_of_nonneg_left (by positivity)

private theorem Fourier_endpoint {p H R : ℝ} (pp : 0<p) (hp : 0 ≤ H) (rp : 0<R) :
    (min H (p/R))*R ≤ p ∧ (min H (p/R))*sqrt R ≤ sqrt H*sqrt p := by
  let E:=min H (p/R)
  have e0 : 0 ≤ E := le_min hp (div_nonneg pp.le rp.le)
  have ep : E*R ≤ p := (le_div_iff₀ rp).mp (min_le_right ..)
  refine ⟨ep,?_⟩
  change E*sqrt R ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt rp.le,sq_sqrt hp,sq_sqrt pp.le,pow_two,mul_assoc]
  exact mul_le_mul (min_le_left ..) ep (mul_nonneg e0 rp.le) hp

theorem hurwitz_fkm_packet_budget {p U R S M : ℕ} (pp : 0<p) (up : 0<U) (rp : 0<R) (sp : 0<S)
    {H V : ℝ} (hp : 0 ≤ H) (vp : 0 ≤ V) :
    let P:ℝ:=p
    let u:ℝ:=U
    let r:ℝ:=R
    let s:ℝ:=S
    let m:ℝ:=M
    let N:=R*S*U
    let j:ℝ:=((min p (N+1):ℕ):ℝ)
    let w:ℝ:=(N/p+1:ℕ)
    let F:=min H (P/r)*min V (P/s)
    F*(w*(2*sqrt m*j+2*m*sqrt j*P^((1:ℝ)/4)*sqrt (3+2*log P)))  ≤
      4*sqrt m*u*P^2+
      (4*m*sqrt u*(sqrt H*sqrt V)*P+4*m*u*P^2/sqrt P)*P^((1:ℝ)/4)*sqrt (3+2*log P) := by
  intro P u r s m N j w F
  have r0 : 0<r := Nat.cast_pos.mpr rp
  have s0 : 0<s := Nat.cast_pos.mpr sp
  have p0 : 0<P := Nat.cast_pos.mpr pp
  have u0 : 0<u := Nat.cast_pos.mpr up
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have f0 : 0 ≤ F := mul_nonneg (le_min hp (div_nonneg p0.le r0.le)) (le_min vp (div_nonneg p0.le s0.le))
  have w0 : 0 ≤ w := Nat.cast_nonneg _
  have fold:=folding_cost pp (Nat.mul_pos (Nat.mul_pos rp sp) up)
  change w*j ≤ 2*(N:ℝ) ∧ w*sqrt j ≤ 2*sqrt (N:ℝ)+2*(N:ℝ)/sqrt P at fold
  have rn : (N:ℝ)=r*s*u := by dsimp only [N,r,s,u];push_cast;rfl
  have a:=Fourier_endpoint p0 hp r0
  have b:=Fourier_endpoint p0 vp s0
  have e : F*(N:ℝ) ≤ P^2*u := by
    have z:=mul_le_mul a.1 b.1 (mul_nonneg (le_min vp (div_nonneg p0.le s0.le)) s0.le) p0.le
    rw [rn];dsimp only [F]
    calc
      _=(min H (P/r)*r)*(min V (P/s)*s)*u := by ring
      _  ≤  _ := by simpa only [pow_two] using mul_le_mul_of_nonneg_right z u0.le
  have q : F*sqrt (N:ℝ) ≤ sqrt H*sqrt V*P*sqrt u := by
    have z:=mul_le_mul a.2 b.2 (mul_nonneg (le_min vp (div_nonneg p0.le s0.le)) (sqrt_nonneg _))
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    rw [rn,sqrt_mul (mul_nonneg r0.le s0.le),sqrt_mul r0.le];dsimp only [F]
    calc
      _=(min H (P/r)*sqrt r)*(min V (P/s)*sqrt s)*sqrt u := by ring
      _  ≤  ((sqrt H*sqrt P)*(sqrt V*sqrt P))*sqrt u := mul_le_mul_of_nonneg_right z (sqrt_nonneg _)
      _ = _ := by rw [show (sqrt H*sqrt P)*(sqrt V*sqrt P)=sqrt H*sqrt V*(sqrt P)^2 by ring,sq_sqrt p0.le]
  have k1 : F*(w*j) ≤ 2*(P^2*u) := (mul_le_mul_of_nonneg_left fold.1 f0).trans (by nlinarith only [e])
  have k2 : F*(w*sqrt j) ≤ 2*(sqrt H*sqrt V*P*sqrt u)+2*(P^2*u)/sqrt P := by
    apply (mul_le_mul_of_nonneg_left fold.2 f0).trans
    have t:=div_le_div_of_nonneg_right e (sqrt_nonneg P)
    calc
      _ = 2*(F*sqrt (N:ℝ))+2*(F*(N:ℝ)/sqrt P) := by ring
      _ ≤ _ := by linear_combination 2*q+2*t
  let L:=P^((1:ℝ)/4)*sqrt (3+2*log P)
  have l0 : 0 ≤ L := mul_nonneg (rpow_nonneg p0.le _) (sqrt_nonneg _)
  calc
    _=2*sqrt m*(F*(w*j))+2*m*(F*(w*sqrt j))*L := by dsimp only [L];ring
    _  ≤  2*sqrt m*(2*(P^2*u))+2*m*(2*(sqrt H*sqrt V*P*sqrt u)+2*(P^2*u)/sqrt P)*L := by gcongr
    _ = _ := by dsimp only [L];ring

end YoungWu
end

-- KswxFold
section
open Finset Real
namespace YoungWu

private def positiveResidue (p n : ℕ) := (n-1) % p+1
private theorem posrep {p n : ℕ} [NeZero p] (np : 0<n) :
    1≤positiveResidue p n ∧ positiveResidue p n≤p ∧ positiveResidue p n≤n ∧
      ((positiveResidue p n:ℕ):ZMod p)=(n:ZMod p) := by
  unfold positiveResidue
  have nb:=Nat.mod_le (n-1) p
  have pb:=Nat.mod_lt (n-1) (NeZero.pos p)
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [Nat.cast_add_one,ZMod.natCast_mod,Nat.cast_sub np,Nat.cast_one];ring

noncomputable def hurwitzKswxLength (p V : ℝ) :=
  V^(7/8:ℝ)*p^(1/8:ℝ)+V^(1/2:ℝ)*p^(1/4:ℝ)

theorem hurwitz_folded_kswx {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0<C ∧ ∀ (p N A V : ℕ) [Fact p.Prime],
    3≤p → 0<N → 0<V → A+V<p → ∀ (a : ℤ),a.natAbs.Coprime p →
    ∀ (f g : ℕ→ℂ) {B : ℝ},0<B → (∀ n∈Icc 1 N,‖f n‖≤B) → (∀ v∈Ioc A (A+V),‖g v‖≤1) →
    ‖∑ n∈Icc 1 N,∑ v∈Ioc A (A+V),f n*g v*ZMod.stdAddChar ((a:ZMod p)*(n:ZMod p)*(v:ZMod p)⁻¹)‖≤
      (((N/p+1:ℕ):ℝ)*B)*(C*(p:ℝ)^ε*((min p N:ℕ):ℝ)^(3/4:ℝ)*hurwitzKswxLength p V) := by
  obtain ⟨C,cp,sk⟩:=Conjectures.Goldbach.ShparlinskiKswx2023IncompleteBilinearKloosterman ε et
  refine ⟨C,cp,fun p N A V _ p3 np vp final a cop f g {B} bp hf hg=>?_⟩
  let J:=Icc 1 (min p N)
  let S (r:ℕ):=(Icc 1 N).filter (fun n=>positiveResidue p n=r)
  let b (r:ℕ):=∑ n∈S r,f n
  let Q:=((N/p+1:ℕ):ℝ)*B
  have q0 : 0<Q := by dsimp only [Q];positivity
  have jcard : J.card=min p N := by simp [J]
  have cap (r) : (S r).card≤N/p+1 := by
    apply (card_le_card_of_injOn (s:=S r) (t:=range (N/p+1)) (fun n=>(n-1)/p) ?_ ?_).trans_eq (card_range _)
    · intro n hn;exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((Nat.sub_le ..).trans (mem_Icc.mp (mem_filter.mp hn).1).2)))
    · intro n hn m hm e
      have h : positiveResidue p n=positiveResidue p m := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
      have np:=(mem_Icc.mp (mem_filter.mp hn).1).1
      have mp:=(mem_Icc.mp (mem_filter.mp hm).1).1
      unfold positiveResidue at h
      have z:=Nat.mod_add_div (n-1) p
      have w:=Nat.mod_add_div (m-1) p
      change (n-1)/p=(m-1)/p at e;rw [e] at z;omega
  have bn (r : ℕ) : ‖b r‖≤Q := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (fun n (hn:n∈S r)=>hf n (mem_filter.mp hn).1)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap r)) bp.le
  let b' (r:ℕ):=b r/(Q:ℂ)
  have nb (r) (_:r∈J) : ‖b' r‖≤1 := by
    dsimp only [b'];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg q0.le];exact (div_le_one q0).mpr (bn r)
  have iff : Icc (A+1) (A+V)=Ioc A (A+V) := by ext v;simp only [mem_Icc,mem_Ioc,Nat.add_one_le_iff]
  have sigma:=sk p A V a J b' g p3 (Fact.out:p.Prime) (Icc_subset_Icc_right (Nat.min_le_left ..))
    (by rw [jcard];omega) vp (by omega) cop nb (fun n h=>hg n (iff ▸ h))
  rw [jcard,iff] at sigma
  let E (r n : ℕ):=ZMod.stdAddChar ((a:ZMod p)*(r:ZMod p)*(n:ZMod p)⁻¹)
  have conv (r n : ℕ) : E r n=Complex.exp (2*(Real.pi:ℂ)*Complex.I*((((a*(r:ℤ)*(((n:ZMod p)⁻¹).val:ℤ)):ℤ):ℂ)/(p:ℂ))) := by
    have h:=ZMod.stdAddChar_coe (N:=p) (a*(r:ℤ)*(((n:ZMod p)⁻¹).val:ℤ))
    push_cast at h;rw [ZMod.natCast_zmod_val] at h;dsimp only [E];rw [h];congr 1;push_cast;ring
  simp_rw [←conv] at sigma
  have maps (n) (hn:n∈Icc 1 N) : positiveResidue p n∈J := by
    obtain ⟨lo,hi,nb,_⟩:=posrep (p:=p) (mem_Icc.mp hn).1
    exact mem_Icc.mpr ⟨lo,le_min hi (nb.trans (mem_Icc.mp hn).2)⟩
  have eq : (∑ n∈Icc 1 N,∑ v∈Ioc A (A+V),f n*g v*E n v)=
      (Q:ℂ)*(∑ r∈J,∑ v∈Ioc A (A+V),b' r*g v*E r v) := by
    rw [←sum_fiberwise_of_maps_to maps (fun n=>∑ v∈Ioc A (A+V),f n*g v*E n v),mul_sum]
    apply sum_congr rfl;intro r _
    rw [sum_comm,mul_sum];apply sum_congr rfl;intro v _
    rw [show (Q:ℂ)*(b' r*g v*E r v)=b r*g v*E r v by dsimp only [b'];field_simp [Complex.ofReal_ne_zero.mpr q0.ne']]
    dsimp only [b];simp only [sum_mul]
    apply sum_congr rfl;intro n hn
    have eq := (posrep (p:=p) (mem_Icc.mp (mem_filter.mp hn).1).1).2.2.2
    rw [(mem_filter.mp hn).2] at eq
    dsimp only [E];rw [eq]
  change ‖∑ n∈Icc 1 N,∑ v∈Ioc A (A+V),f n*g v*E n v‖≤_
  rw [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg q0.le]
  exact mul_le_mul_of_nonneg_left sigma q0.le

end YoungWu
end

-- KswxTriple
section
open Finset Real
namespace YoungWu

theorem hurwitz_three_product_weight {ε : ℝ} (he : 0<ε) : ∃ C : ℝ,0<C ∧ ∀ (p R S U : ℕ) [Fact p.Prime],
    R≤p → S≤p → U≤p → ∀ v w g : ℕ→ℂ,
    (∀ k∈Icc 1 R,‖v k‖≤1) → (∀ k∈Icc 1 S,‖w k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    ∀ n∈Icc 1 (R*S*U),‖hardThreeProduct R S U v w g n‖≤C*(p:ℝ)^ε := by
  obtain ⟨D,dp,tau⟩:=QuarticEqualGapDivisors.card_divisors_le_rpow (by positivity : 0<ε/6)
  refine ⟨D^2,by positivity,fun p R S U _ rp sp up v w g vb wb gb=>?_⟩
  let N:=R*S*U
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have ub : R*S≤p^3 := by
    calc
      _ ≤ p*p := Nat.mul_le_mul rp sp
      _ ≤ _ := by rw [pow_succ,pow_two];exact Nat.le_mul_of_pos_right _ (Fact.out : Nat.Prime p).pos
  have NB : N≤p^3 := by dsimp only [N];rw [pow_succ,pow_two];exact Nat.mul_le_mul (Nat.mul_le_mul rp sp) up
  let B:=D*(p:ℝ)^(ε/2)
  have bp : 0<B := mul_pos dp (rpow_pos_of_pos p0 _)
  have divs {n : ℕ} (hn : 0<n) (hb : n≤p^3) : (n.divisors.card:ℝ)≤B := by
    apply (tau n hn.ne').trans
    apply mul_le_mul_of_nonneg_left _ dp.le
    calc
      _ ≤ ((p:ℝ)^3)^(ε/6) := rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hb) (by positivity)
      _ = _ := by rw [←rpow_natCast_mul p0.le];congr 1;push_cast;ring
  let G:=hardThreeProduct R S U v w g
  have Gbound (n : ℕ) (hn : n∈Icc 1 N) : ‖G n‖≤B*B := by
    apply (opposite_product_weight_bound (R*S) U _ bp.le (fun t ht u hu=>by
      rw [norm_mul];apply (mul_le_mul_of_nonneg_right (opposite_product_weight_bound R S _ zero_le_one
        (fun r hr s hs=>by rw [norm_mul];simpa using mul_le_mul (vb r hr) (wb s hs) (norm_nonneg _) zero_le_one) t) (norm_nonneg _)).trans
      rw [mul_one];exact (mul_le_mul (divs (mem_Icc.mp ht).1 ((mem_Icc.mp ht).2.trans ub)) (gb u hu) (norm_nonneg _) bp.le).trans_eq (mul_one _))
      n).trans (mul_le_mul_of_nonneg_right (divs (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans NB)) bp.le)
  have eq : B*B=D^2*(p:ℝ)^ε := by calc
    _ = D^2*((p:ℝ)^(ε/2)*(p:ℝ)^(ε/2)) := by dsimp only [B];ring
    _ = _ := by rw [←rpow_add p0,show ε/2+ε/2=ε by ring]
  intro n hn;exact (Gbound n hn).trans_eq eq

theorem hurwitz_three_short_kswx {ε : ℝ} (he : 0<ε) : ∃ C : ℝ,0<C ∧ ∀ (p R S U A V : ℕ) [Fact p.Prime],
    3≤p → 0<R → R≤p → 0<S → S≤p → 0<U → U≤p → 0<V → A+V<p →
    ∀ a : ℤ,a.natAbs.Coprime p → ∀ v w g h : ℕ→ℂ,
    (∀ k∈Icc 1 R,‖v k‖≤1) → (∀ k∈Icc 1 S,‖w k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    (∀ n∈Ioc A (A+V),‖h n‖≤1) →
    let N:=R*S*U
    ‖∑ u∈Icc 1 U,∑ r∈Icc 1 R,∑ s∈Icc 1 S,(v r*w s)*(g u*(∑ t∈Ioc A (A+V),
      h t*ZMod.stdAddChar ((a:ZMod p)*((r*s*u:ℕ):ZMod p)*(t:ZMod p)⁻¹)))‖≤
       C*(p:ℝ)^ε*(((N/p+1:ℕ):ℝ)*((min p N:ℕ):ℝ)^(3/4:ℝ))*hurwitzKswxLength p V := by
  obtain ⟨C,cp,ks⟩:=hurwitz_folded_kswx (show 0<ε/2 by linarith)
  obtain ⟨D,dp,tau⟩:=hurwitz_three_product_weight (show 0<ε/2 by linarith)
  refine ⟨C*D,mul_pos cp dp,fun p R S U A V _ p3 r0 rp s0 sp u0 up v0 ap a cop v w g h vb wb gb hb=>?_⟩
  intro N
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  let G:=hardThreeProduct R S U v w g
  have k:=ks p N A V p3 (by dsimp only [N];positivity) v0 ap a cop G h
    (mul_pos dp (rpow_pos_of_pos p0 _)) (tau p R S U rp sp up v w g vb wb gb) hb
  rw [hard_three_product_collect R S U v w g (fun n=>∑ t∈Ioc A (A+V),h t*ZMod.stdAddChar ((a:ZMod p)*(n:ZMod p)*(t:ZMod p)⁻¹))]
  change ‖∑ n∈Icc 1 N,G n*(∑ t∈Ioc A (A+V),h t*_)‖≤_
  simp only [mul_sum,←mul_assoc]
  apply k.trans_eq
  rw [show (p:ℝ)^ε=(p:ℝ)^(ε/2)*(p:ℝ)^(ε/2) by rw [←rpow_add p0];congr 1;ring]
  ring

end YoungWu
end

-- KswxGeometry
section
open Real
namespace YoungWu

theorem hurwitz_kswx_fold_size {p N : ℕ} (hp : 0<p) :
    (((N/p+1:ℕ):ℝ)*((min p N:ℕ):ℝ)^(3/4:ℝ)) ≤
      2*((N:ℝ)^(3/4:ℝ)+(N:ℝ)/(p:ℝ)^(1/4:ℝ)) := by
  have p0 : 0<(p:ℝ) := by exact_mod_cast hp
  by_cases h : N<p
  · rw [min_eq_right h.le,Nat.div_eq_of_lt h]
    push_cast
    have n0 : 0≤(N:ℝ)^(3/4:ℝ) := by positivity
    have k : 0≤(N:ℝ)/(p:ℝ)^(1/4:ℝ) := by positivity
    linarith
  · have h':p≤N := Nat.le_of_not_lt h
    rw [min_eq_left h']
    have n1 : (1:ℝ)≤N/p := (one_le_div p0).mpr (by exact_mod_cast h')
    have d : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := by
      apply (le_div_iff₀ p0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    have eq : (N:ℝ)/p*(p:ℝ)^(3/4:ℝ) = (N:ℝ)/(p:ℝ)^(1/4:ℝ) := by
      field_simp [p0.ne',(rpow_pos_of_pos p0 (1/4:ℝ)).ne']
      rw [mul_assoc,←rpow_add p0];norm_num
    calc
      _ ≤ 2*((N:ℝ)/p)*(p:ℝ)^(3/4:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (rpow_nonneg p0.le _)
        push_cast;linarith
      _ = 2*((N:ℝ)/(p:ℝ)^(1/4:ℝ)) := by rw [mul_assoc,eq]
      _ ≤ _ := by linarith [rpow_nonneg (Nat.cast_nonneg N) (3/4:ℝ)]

theorem hurwitz_kswx_packet_geometry {p M R U : ℕ} (p0 : 0<p) (r0 : 0<R)
    {H : ℝ} (hp : 0<H) :
    min H ((p:ℝ)/R)*(((M*R*U/p+1:ℕ):ℝ)*((min p (M*R*U):ℕ):ℝ)^(3/4:ℝ)) ≤
      2*(p:ℝ)^(3/4:ℝ)*(H^(1/4:ℝ)*((M:ℝ)*U)^(3/4:ℝ)+(M:ℝ)*U) := by
  let F := min H ((p:ℝ)/R)
  have pp : 0<(p:ℝ) := by exact_mod_cast p0
  have rp : 0<(R:ℝ) := by exact_mod_cast r0
  have fp : 0<F := lt_min hp (div_pos pp rp)
  have fH : F≤H := min_le_left ..
  have fR : F*(R:ℝ)≤p := (le_div_iff₀ rp).mp (min_le_right ..)
  have c (x : ℝ) (xp : 0<x) : x^(1/4:ℝ)*x^(3/4:ℝ)=x := by rw [←rpow_add xp];norm_num
  have a : F*(R:ℝ)^(3/4:ℝ) ≤ H^(1/4:ℝ)*(p:ℝ)^(3/4:ℝ) := by
    calc
      _ = F^(1/4:ℝ)*(F*(R:ℝ))^(3/4:ℝ) := by rw [mul_rpow fp.le rp.le,←mul_assoc,c F fp]
      _ ≤ _ := mul_le_mul (rpow_le_rpow fp.le fH (by norm_num)) (rpow_le_rpow (by positivity) fR (by norm_num)) (by positivity) (by positivity)
  have A : F*((M*R*U:ℕ):ℝ)^(3/4:ℝ) ≤ H^(1/4:ℝ)*(p:ℝ)^(3/4:ℝ)*((M:ℝ)*U)^(3/4:ℝ) := by
    push_cast
    rw [show (M:ℝ)*R*U=(R:ℝ)*((M:ℝ)*U) by ring,mul_rpow rp.le (by positivity),←mul_assoc]
    exact mul_le_mul_of_nonneg_right a (by positivity)
  have B : F*(((M*R*U:ℕ):ℝ)/(p:ℝ)^(1/4:ℝ)) ≤ (p:ℝ)^(3/4:ℝ)*((M:ℝ)*U) := by
    rw [←mul_div_assoc,div_le_iff₀ (rpow_pos_of_pos pp _)]
    push_cast
    calc
      _ = F*R*((M:ℝ)*U) := by ring
      _ ≤ (p:ℝ)*((M:ℝ)*U) := mul_le_mul_of_nonneg_right fR (by positivity)
      _ = ((p:ℝ)^(1/4:ℝ)*(p:ℝ)^(3/4:ℝ))*((M:ℝ)*U) := by rw [c (p:ℝ) pp]
      _ = _ := by ring
  calc
    _ ≤ F*(2*(((M*R*U:ℕ):ℝ)^(3/4:ℝ)+((M*R*U:ℕ):ℝ)/(p:ℝ)^(1/4:ℝ))) :=
      mul_le_mul_of_nonneg_left (hurwitz_kswx_fold_size p0) fp.le
    _ ≤ _ := by nlinarith only [A,B]

end YoungWu
end

-- LayerCakeRectangle
section
open Finset Real MeasureTheory
namespace YoungWu

theorem hurwitz_convex_filter_Ioc (A B : ℕ) (ab : A≤B) (P : ℕ→Prop) [DecidablePred P]
    (ord : ∀ i j k,i≤j → j≤k → P i → P k → P j) :
    ∃ a b,A≤a ∧ a≤b ∧ b≤B ∧ (Ioc A B).filter P=Ioc a b := by
  let T:=(Ioc A B).filter P
  by_cases ne : T.Nonempty
  · let x:=T.min' ne;let y:=T.max' ne
    have xm : x∈T:=min'_mem ..;have ym : y∈T:=max'_mem ..
    have h:=mem_filter.mp xm;have j:=mem_filter.mp ym
    have lo:=(mem_Ioc.mp h.1).1;have up:=(mem_Ioc.mp j.1).2
    have xy : x≤y:=min'_le _ _ ym
    refine ⟨x-1,y,by omega,by omega,up,?_⟩
    ext k;constructor
    · intro hk
      have a:=min'_le T k hk;have b:=le_max' T k hk
      apply mem_Ioc.mpr;change x≤k at a;change k≤y at b;omega
    · intro hk
      obtain ⟨l,r⟩:=mem_Ioc.mp hk
      apply mem_filter.mpr;exact ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ord x k y (by omega) r h.2 j.2⟩
  · exact ⟨A,A,le_rfl,le_rfl,ab,by rw [Ioc_self];exact not_nonempty_iff_eq_empty.mp ne⟩

private theorem integrable_bar (a b c : ℝ) :
    Integrable ((Set.Ioc a b).indicator (fun _ : ℝ=>c)) := by
  exact (integrableOn_const (by simp : volume (Set.Ioc a b) ≠ ⊤)).integrable_indicator measurableSet_Ioc

private theorem bar_integral (a b c : ℝ) :
    (∫ x : ℝ,(Set.Ioc a b).indicator (fun _ : ℝ=>c) x)=max 0 (b-a)*c := by
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul]
  by_cases h : a≤b
  · rw [Real.volume_real_Ioc_of_le h,max_eq_right (sub_nonneg.mpr h)]
  · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge h),measureReal_empty,zero_mul,max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),zero_mul]

theorem hurwitz_ramp_from_cuts {ι κ : Type*} (S : Finset ι) (T : Finset κ) (F : ι→ℝ) (G : κ→ℝ)
    (E : ι→κ→ℝ) {R D : ℝ} (r0 : 0≤R) (_d0 : 0≤D)
    (fR : ∀ i∈S,F i≤R) (gR : ∀ j∈T,-R≤G j)
    (cuts : ∀ t : ℝ,|∑ i∈S.filter (fun i=>t≤F i),∑ j∈T.filter (fun j=>G j<t),E i j|≤D) :
    |∑ i∈S,∑ j∈T,max 0 (F i-G j)*E i j|≤(2*R)*D := by
  classical
  let h (i : ι) (j : κ) := (Set.Ioc (G j) (F i)).indicator (fun _ : ℝ=>E i j)
  let H (t : ℝ) := ∑ i∈S,∑ j∈T,h i j t
  have integ : Integrable H:=integrable_finsetSum S (fun i _=>integrable_finsetSum T (fun j _=>integrable_bar ..))
  have rep : (∫ t,H t)=∑ i∈S,∑ j∈T,max 0 (F i-G j)*E i j := by
    dsimp only [H];rw [integral_finsetSum S (fun i _=>integrable_finsetSum T (fun j _=>integrable_bar ..))]
    apply sum_congr rfl;intro i _
    rw [integral_finsetSum T (fun j _=>integrable_bar ..)]
    exact sum_congr rfl (fun j _=>bar_integral ..)
  have cut (t : ℝ) : H t=∑ i∈S.filter (fun i=>t≤F i),∑ j∈T.filter (fun j=>G j<t),E i j := by
    dsimp only [H,h];rw [sum_filter];apply sum_congr rfl;intro i _
    rw [sum_filter]
    by_cases u : t≤F i <;> simp [Set.indicator,Set.mem_Ioc,u]
  let B:=(Set.Ioc (-R) R).indicator (fun _ : ℝ=>D)
  have hb (t : ℝ) : ‖H t‖≤B t := by
    by_cases ht : t∈Set.Ioc (-R) R
    · simpa only [Real.norm_eq_abs,B,Set.indicator_of_mem ht,cut] using cuts t
    · have z : H t=0 := by
        apply sum_eq_zero;intro i hi;apply sum_eq_zero;intro j hj
        exact Set.indicator_of_notMem (fun (h : t∈Set.Ioc (G j) (F i))=>ht ⟨lt_of_le_of_lt (gR j hj) h.1,h.2.trans (fR i hi)⟩) _
      simp [B,z,ht]
  rw [←rep,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have h:=integral_mono integ.norm (integrable_bar (-R) R D) hb
  apply h.trans_eq
  rw [bar_integral,max_eq_right (by linarith : (0:ℝ)≤R- -R)];ring

end YoungWu
end

-- AffineRampEstimate
section
open Real Finset
namespace YoungWu

noncomputable def hurwitzConductorRadius (K k : ℕ) : ℝ := (k:ℝ)/K

theorem hurwitz_conductor_radius_mem {K k : ℕ} (kp : 0<K) (hk : k∈Ioc K (K+K)) :
    hurwitzConductorRadius K k∈Set.Icc (1:ℝ) 2 := by
  have kd : (0:ℝ)<K:=Nat.cast_pos.mpr kp
  obtain ⟨a,b⟩:=mem_Ioc.mp hk
  constructor
  · apply (le_div_iff₀ kd).mpr;rw [one_mul];exact_mod_cast a.le
  · apply (div_le_iff₀ kd).mpr;exact_mod_cast (by omega : k≤2*K)

private theorem between_le {a b c t z : ℝ} (ab : a≤b) (bc : b≤c)
    (la : z≤t*a) (lc : z≤t*c) : z≤t*b := by
  rcases le_total 0 t with pos|neg
  · exact la.trans (mul_le_mul_of_nonneg_left ab pos)
  · exact lc.trans (mul_le_mul_of_nonpos_left bc neg)

private theorem between_lt {a b c t z : ℝ} (ab : a≤b) (bc : b≤c)
    (la : t*a<z) (lc : t*c<z) : t*b<z := by
  rcases le_total 0 t with pos|neg
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bc pos) lc
  · exact lt_of_le_of_lt (mul_le_mul_of_nonpos_left ab neg) la

end YoungWu
end

-- TwoAxisRamp
section
open Real Finset
namespace YoungWu
open private weight inv_variation from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay


theorem hurwitz_two_axis_abel_mask {K L : ℕ} (kp : 0<K) (lp : 0<L) (E : ℕ→ℕ→ℝ) {D : ℝ} (d0 : 0≤D)
    (dis : ∀ {a b c d : ℕ},K≤a → a≤b → b≤K+K → L≤c → c≤d → d≤L+L →
      |∑ i∈Ioc a b,∑ j∈Ioc c d,E i j|≤D) {a b c d : ℕ}
    (ka : K≤a) (ab : a≤b) (bk : b≤K+K) (kc : L≤c) (cd : c≤d) (dk : d≤L+L) :
    |∑ i∈Ioc a b,∑ j∈Ioc c d,((K:ℝ)/i)*((L:ℝ)/j)*E i j|≤4*D := by
  have q:=hurwitz_rectangle_abel a b c d (weight K) (weight L) (fun i j=>(E i j:ℂ)) d0
    (fun x hx y hy=>by
      simp only [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
      simpa only [Complex.norm_real,Real.norm_eq_abs] using dis ka (mem_Ioc.mp hx).1.le ((mem_Ioc.mp hx).2.trans bk)
        kc (mem_Ioc.mp hy).1.le ((mem_Ioc.mp hy).2.trans dk))
  have t:=((mul_le_mul (mul_le_mul_of_nonneg_left (inv_variation kp ka ab bk) d0)
    (inv_variation lp kc cd dk) (hurwitz_window_variation_nonneg ..) (by positivity))).trans_eq (by ring : D*2*2=4*D)
  apply le_trans _ t
  convert q using 1
  simp only [weight,←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]

theorem hurwitz_two_axis_ramp_estimate {K L : ℕ} (kp : 0<K) (lp : 0<L) (E : ℕ→ℕ→ℝ) {D B : ℝ} (d0 : 0≤D)
    (dis : ∀ {a b c d : ℕ},K≤a → a≤b → b≤K+K → L≤c → c≤d → d≤L+L →
      |∑ i∈Ioc a b,∑ j∈Ioc c d,E i j|≤D)
    (m w t : ℝ) (hw : |w|≤B) (ht : |t|≤B) :
    let u:=hurwitzConductorRadius K
    let v:=hurwitzConductorRadius L
    |∑ i∈Ioc K (K+K),∑ j∈Ioc L (L+L),E i j*(max 0 (v j*w-(m+u i*t))/(u i*v j))|≤
      8*(|m|+2*B)*D := by
  intro u v
  let I:=Ioc K (K+K)
  let J:=Ioc L (L+L)
  let F (i : ℕ):= -(m+u i*t)
  let G (j : ℕ):= -(v j*w)
  let V (i j : ℕ):=((K:ℝ)/i)*((L:ℝ)/j)*E i j
  have kd : (0:ℝ)<K:=Nat.cast_pos.mpr kp
  have ld : (0:ℝ)<L:=Nat.cast_pos.mpr lp
  have b0:=(abs_nonneg t).trans ht
  have mono {i j : ℕ} (h : i≤j) : u i≤u j:=div_le_div_of_nonneg_right (Nat.cast_le.mpr h) kd.le
  have monv {i j : ℕ} (h : i≤j) : v i≤v j:=div_le_div_of_nonneg_right (Nat.cast_le.mpr h) ld.le
  have cuts (s : ℝ) : |∑ i∈I.filter (fun i=>s≤F i),∑ j∈J.filter (fun j=>G j<s),V i j|≤4*D := by
    have A : ∀ i j k : ℕ,i≤j → j≤k → s≤F i → s≤F k → s≤F j := by
      intro i j k ij jk a c
      have z:=between_le (t:= -t) (z:=s+m) (mono ij) (mono jk)
        (by dsimp only [F] at a;linarith only [a]) (by dsimp only [F] at c;linarith only [c])
      dsimp only [F];linarith only [z]
    have B' : ∀ i j k : ℕ,i≤j → j≤k → G i<s → G k<s → G j<s := by
      intro i j k ij jk a c
      have z:=between_lt (t:= -w) (z:=s) (monv ij) (monv jk)
        (by dsimp only [G] at a;linarith only [a]) (by dsimp only [G] at c;linarith only [c])
      dsimp only [G];linarith only [z]
    obtain ⟨a,b,ka,ab,bk,h⟩:=hurwitz_convex_filter_Ioc K (K+K) (by omega) _ A
    obtain ⟨c,d,kc,cd,dk,q⟩:=hurwitz_convex_filter_Ioc L (L+L) (by omega) _ B'
    dsimp only [I,J];rw [h,q];exact hurwitz_two_axis_abel_mask kp lp E d0 dis ka ab bk kc cd dk
  have mag {S i : ℕ} (sp : 0<S) (hi : i∈Ioc S (S+S)) (a : ℝ) (ha : |a|≤B) : |hurwitzConductorRadius S i*a|≤2*B := by
    have r:=hurwitz_conductor_radius_mem sp hi
    rw [abs_mul,abs_of_nonneg (by linarith only [r.1] : 0≤hurwitzConductorRadius S i)]
    exact mul_le_mul r.2 ha (abs_nonneg _) (by norm_num)
  have fr (i : ℕ) (hi : i∈I) : F i≤|m|+2*B := by
    dsimp only [F];linarith only [neg_abs_le m,(abs_le.mp (mag kp hi t ht)).1]
  have gr (i : ℕ) (hi : i∈J) : -(|m|+2*B)≤G i := by
    dsimp only [G];linarith only [abs_nonneg m,(abs_le.mp (mag lp hi w hw)).2]
  have h:=hurwitz_ramp_from_cuts I J F G V (by positivity) (by positivity) fr gr cuts
  apply le_trans _ (h.trans_eq (by ring))
  apply le_of_eq;congr 1
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  dsimp only [F,G,V,u,v,hurwitzConductorRadius]
  rw [show -(m+(i:ℝ)/K*t)- -((j:ℝ)/L*w)=(j:ℝ)/L*w-(m+(i:ℝ)/K*t) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring

end YoungWu
end

-- SwitchedRectangleMean
section
open Finset Real
namespace YoungWu

def hurwitzSwitchedDeterminant (p r : ℕ) (s : Bool) : ℤ := if s then -(r*p:ℕ) else (r*p:ℕ)

end YoungWu
end

-- SwitchedPhysicalRow
section
open Finset Real
namespace YoungWu

def hurwitzSwitchedShortProduct (s : Bool) (k u : ℕ) : ℤ := if s then (k*u:ℕ) else -(k*u:ℕ)

private theorem phase {p h r k u : ℕ} (s : Bool) :
    (r:ZMod h)*p+(hurwitzSwitchedShortProduct s k u:ZMod h)=0 ↔ (k:ZMod h)*u=(hurwitzSwitchedDeterminant p r s:ZMod h) := by
  cases s <;> simp only [hurwitzSwitchedShortProduct,hurwitzSwitchedDeterminant,Bool.false_eq_true,ite_false,ite_true,
    Int.cast_neg,Int.cast_mul,Int.cast_natCast,Nat.cast_mul] <;> constructor <;> intro w <;> first | linear_combination w | linear_combination -w

end YoungWu
end

-- CriticalUnitDensity
section
open Real Finset
open scoped Classical
namespace YoungWu
open private floor_diff from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay

private theorem unit_prefix (q n:ℕ) (qp:0<q):
    |((Ioc 0 n).filter (fun k=>k.Coprime q)).card-(n:ℝ)*(q.totient:ℝ)/q|≤(q.divisors.card:ℝ):=by
  have mob:=hurwitz_primitive_window_moebius qp 0 n (fun _=>(1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.zero_div,Nat.card_Ioc,Nat.sub_zero] at mob
  rw [mob,mul_div_assoc,←hurwitz_totient_moebius_fraction qp,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑_d∈q.divisors,(1:ℝ):=by
      apply sum_le_sum;intro d hd
      have f:=floor_diff n d (Nat.pos_of_mem_divisors hd)
      rw [show (ArithmeticFunction.moebius d:ℝ)*(n/d:ℕ)-(n:ℝ)*((ArithmeticFunction.moebius d:ℝ)/d)=
        -(ArithmeticFunction.moebius d:ℝ)*((n:ℝ)/d-(n/d:ℕ)) by ring,
        abs_mul,abs_neg,abs_of_nonneg f.1]
      exact (mul_le_mul (show |(ArithmeticFunction.moebius d:ℝ)|≤1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)) f.2 f.1 zero_le_one).trans_eq (one_mul _)
    _=_:=by simp

private theorem unit_interval (q a b:ℕ) (qp:0<q) (ab:a≤b):
    |∑k∈Ioc a b,((if k.Coprime q then (1:ℝ) else 0)-(q.totient:ℝ)/q)|≤2*(q.divisors.card:ℝ):=by
  let f:=fun k:ℕ=>(if k.Coprime q then (1:ℝ) else 0)-(q.totient:ℝ)/q
  have pref (n:ℕ):|∑k∈Ioc 0 n,f k|≤(q.divisors.card:ℝ):=by
    dsimp only [f];rw [sum_sub_distrib,←sum_filter,sum_const,sum_const]
    simpa only [nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero,mul_div_assoc] using unit_prefix q n qp
  have split:=sum_Ioc_consecutive f (Nat.zero_le a) ab
  change |∑k∈Ioc a b,f k|≤_
  rw [show (∑k∈Ioc a b,f k)=(∑k∈Ioc 0 b,f k)-(∑k∈Ioc 0 a,f k) by linarith only [split]]
  exact (abs_sub ..).trans ((add_le_add (pref b) (pref a)).trans_eq (by ring))

end YoungWu
end

-- FactorCompletion
section
open Finset
namespace YoungWu

noncomputable def factorWindowSum (j k l : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ u ∈ (Icc 1 (2*2^k)) ×ˢ (Icc 1 (2*2^l)),
    ((scaleWindow k u.1*scaleWindow l u.2:ℝ):ℂ)*((scaleWindow j (u.1*u.2):ℂ)*F (u.1*u.2))

noncomputable def primitiveFactorCell (p i j k l : ℕ) [Fact p.Prime] : ℂ :=
  ((p-2:ℕ):ℂ)⁻¹*∑ m ∈ Icc 1 (2*2^i),(scaleWindow i m:ℂ)*(m.divisors.card:ℂ)*
    factorWindowSum j k l (fun n => primeParityKernel (m:ZMod p) (n:ZMod p) (fun κ => weightedDivisor p κ m n))

open MeasureTheory
open scoped ContDiff

end YoungWu
end

-- ShareHarmonic
section
open Complex MeasureTheory Finset Set
open scoped ContDiff Interval Topology
namespace YoungWu

private noncomputable def ρ := divisorShare 1
private noncomputable def D := deriv ρ

private lemma rho_smooth {x : ℝ} (hx : 0<x) : ContDiffAt ℝ ∞ ρ x := divisor_share_smooth 1 hx

private lemma density_cont {a b : ℝ} (ha : 0<a) (hab : a≤b) : ContinuousOn D [[a,b]] := by
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  have hs := rho_smooth (ha.trans_le hx.1)
  exact ((hs.derivWithin (m := 0) (by decide)).continuousAt).continuousWithinAt

private noncomputable def J := Set.Ioc (1/2:ℝ) 2

private lemma density_integrable : IntegrableOn D J := by
  exact ((density_cont (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)≤2)).intervalIntegrable).1

end YoungWu
end

-- TransitionGrid
section
open Finset Complex MeasureTheory
namespace YoungWu

noncomputable def weightedOrderedCell (p : ℕ) [Fact p.Prime] (ij kl : ℕ×ℕ) : ℂ :=
  (if kl.1=kl.2 then (1:ℂ) else 2)*primitiveFactorCell p (min ij.1 ij.2) (max ij.1 ij.2) kl.1 kl.2

end YoungWu

open Complex Finset
namespace YoungWu

theorem nonunit_product_fiber_vanishes {q : ℕ} [NeZero q] (p : (ZMod q)ˣ) (v k n : ZMod q)
    (hv : ¬IsUnit v) :
    (∑ u : ZMod q, if v*u=k then ZMod.stdAddChar ((p:ZMod q)*u+n*v) else 0)=0 := by
  classical
  have witness : ∃ t : ZMod q,t≠0 ∧ v*t=0 := by
    by_contra! H
    apply hv
    apply IsLeftRegular.isUnit_of_finite
    intro a b e
    change v*a=v*b at e
    exact sub_eq_zero.mp (by
      by_contra h
      exact H (a-b) h (by rw [mul_sub,e,sub_self]))
  obtain ⟨t,tn,tv⟩ := witness
  let F (u : ZMod q) := if v*u=k then ZMod.stdAddChar ((p:ZMod q)*u+n*v) else 0
  let w := ZMod.stdAddChar ((p:ZMod q)*t)
  have w1 : w≠1 := by
    intro e
    have h := ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm)
    apply tn
    exact p.mul_right_inj.mp (h.trans (mul_zero (p:ZMod q)).symm)
  have shift (u : ZMod q) : F (u+t)=w*F u := by
    dsimp only [F,w]
    rw [mul_add,tv,add_zero]
    split_ifs with h
    · rw [←AddChar.map_add_eq_mul];congr 1;ring
    · rw [mul_zero]
  have perm : (∑ u : ZMod q,F (u+t))=∑ u : ZMod q,F u := Equiv.sum_comp (Equiv.addRight t) F
  simp only [shift,←mul_sum] at perm
  change (∑ u : ZMod q,F u)=0
  exact (mul_eq_zero.mp (show (w-1)*(∑ u : ZMod q,F u)=0 by rw [sub_mul,one_mul,perm,sub_self])).resolve_left (sub_ne_zero.mpr w1)

theorem est_shift_product_fibers {q : ℕ} [NeZero q] (p : (ZMod q)ˣ) (k n : ZMod q) :
    estKloosterman ((p:ZMod q)*k) n =
      ∑ v : ZMod q,∑ u : ZMod q,if v*u=k then ZMod.stdAddChar ((p:ZMod q)*u+n*v) else 0 := by
  classical
  let F (v : ZMod q) := ∑ u : ZMod q,if v*u=k then ZMod.stdAddChar ((p:ZMod q)*u+n*v) else 0
  have unitRow (v : (ZMod q)ˣ) : F (v:ZMod q)=ZMod.stdAddChar ((p:ZMod q)*((↑v⁻¹:ZMod q)*k)+n*(v:ZMod q)) := by
    let x := (↑v⁻¹:ZMod q)*k
    have char (u : ZMod q) : (v:ZMod q)*u=k ↔ u=x := by
      constructor
      · intro h;dsimp only [x];rw [←h,v.inv_mul_cancel_left]
      · rintro rfl;exact v.mul_inv_cancel_left _
    dsimp only [F];simp_rw [char];simp [x]
  let U := (univ : Finset ((ZMod q)ˣ)).image (fun (a : (ZMod q)ˣ) => (a:ZMod q))
  have outer : (∑ v : ZMod q,F v)=∑ v∈U,F v := by
    symm;apply sum_subset (subset_univ _)
    intro v _ hv
    apply nonunit_product_fiber_vanishes
    intro unit
    exact hv (mem_image.mpr ⟨unit.unit,mem_univ _,unit.unit_spec⟩)
  change estKloosterman _ n=∑ v : ZMod q,F v
  rw [outer]
  dsimp only [U]
  rw [sum_image (fun a _ b _ e => Units.ext e)]
  simp_rw [unitRow]
  unfold estKloosterman
  refine sum_bij' (fun u _ => u⁻¹) (fun u _ => u⁻¹) (by simp) (by simp) (by simp) (by simp) ?_
  intro u _
  simp only [inv_inv];congr 1;ring

end YoungWu

open Complex Finset
namespace YoungWu

private theorem allResidues {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    (∑ v : ZMod q,F v) = ∑ b ∈ range q,F (b:ZMod q) := by
  apply sum_bij (fun v _ => v.val)
  · intro v _; exact mem_range.mpr (ZMod.val_lt _)
  · intro v _ w _ h; simpa using congrArg (fun n : ℕ => (n:ZMod q)) h
  · intro b hb; exact ⟨(b:ZMod q),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hb)⟩
  · intro v _; simp

private theorem liftBlocks (d Q : ℕ) (F : ℕ → ℂ) :
    (∑ b ∈ range (d*Q),F b)=∑ r ∈ range Q,∑ j ∈ range d,F (r+Q*j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro r _
    congr 1
    ring

private theorem scaledCharacter (d Q : ℕ) [NeZero d] [NeZero Q] (t : ℤ) :
    ZMod.stdAddChar (((d:ℤ)*t:ℤ):ZMod (d*Q))=ZMod.stdAddChar (t:ZMod Q) := by
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  have hd : (d:ℂ)≠0 := by exact_mod_cast NeZero.ne d
  have hq : (Q:ℂ)≠0 := by exact_mod_cast NeZero.ne Q
  field_simp

private theorem sumLifts (d Q : ℕ) [NeZero d] [NeZero Q] (n base : ℤ) :
    (∑ j ∈ range d,ZMod.stdAddChar ((base+n*(Q:ℤ)*j:ℤ):ZMod (d*Q))) =
      if (d:ℤ) ∣ n then (d:ℂ)*ZMod.stdAddChar (base:ZMod (d*Q)) else 0 := by
  have χ (j : ℕ) : ZMod.stdAddChar ((base+n*(Q:ℤ)*j:ℤ):ZMod (d*Q)) =
      ZMod.stdAddChar (base:ZMod (d*Q))*ZMod.stdAddChar ((n:ZMod d)*(j:ZMod d)) := by
    rw [show base+n*(Q:ℤ)*j=base+(Q:ℤ)*(n*j) by ring,Int.cast_add,AddChar.map_add_eq_mul]
    congr 1
    rw [show (n:ZMod d)*(j:ZMod d)=((n*(j:ℤ):ℤ):ZMod d) by simp,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
    push_cast
    congr 1
    have hd : (d:ℂ)≠0 := by exact_mod_cast NeZero.ne d
    have hq : (Q:ℂ)≠0 := by exact_mod_cast NeZero.ne Q
    field_simp
  simp_rw [χ]
  rw [←mul_sum,←allResidues (fun v : ZMod d => ZMod.stdAddChar ((n:ZMod d)*v))]
  have ortho := AddChar.sum_mulShift (n:ZMod d) (ZMod.isPrimitive_stdAddChar d)
  simp only [ZMod.card,Nat.cast_ite,Nat.cast_zero] at ortho
  rw [show (∑ v : ZMod d,ZMod.stdAddChar ((n:ZMod d)*v))=
    (if (n:ZMod d)=0 then (d:ℂ) else 0) by simpa [mul_comm] using ortho]
  by_cases hn : (d:ℤ) ∣ n <;> simp [ZMod.intCast_zmod_eq_zero_iff_dvd,hn,mul_comm]

private noncomputable def selbergRow (q p k : ℕ) [NeZero q] (n : ℤ) (u : ℕ) : ℂ :=
  ∑ v ∈ range q,if u*v ≡ k [MOD q] then ZMod.stdAddChar (((p*u:ℕ)+n*v:ℤ):ZMod q) else 0

private theorem absentShift (d Q p k a : ℕ) [NeZero d] [NeZero Q] (n : ℤ) (hk : ¬d∣k) :
    selbergRow (d*Q) p k n (d*a) = 0 := by
  apply sum_eq_zero
  intro b _
  apply ite_eq_right
  intro e
  exact hk ((e.dvd_iff (dvd_mul_right d Q)).mp (dvd_mul_of_dvd_left (dvd_mul_right d a) b))

private theorem liftShift (d Q p K : ℕ) [NeZero d] [NeZero Q] (n : ℤ) (a : (ZMod Q)ˣ) :
    selbergRow (d*Q) p (d*K) n (d*(a:ZMod Q).val) =
      if (d:ℤ) ∣ n then
        (d:ℂ)*ZMod.stdAddChar ((p:ZMod Q)*(a:ZMod Q)+((n/d:ℤ):ZMod Q)*(K:ZMod Q)*(↑a⁻¹:ZMod Q))
      else 0 := by
  let r0 := (↑a⁻¹:ZMod Q)*(K:ZMod Q)
  have crit (r j : ℕ) :
      d*(a:ZMod Q).val*(r+Q*j) ≡ d*K [MOD d*Q] ↔ (r:ZMod Q)=r0 := by
    rw [Nat.mul_assoc,Nat.ModEq.mul_left_cancel_iff' (NeZero.ne d),←ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero]
    constructor
    · intro e; dsimp [r0]; rw [←e,a.inv_mul_cancel_left]
    · rintro e; rw [e]; exact a.mul_inv_cancel_left _
  unfold selbergRow
  rw [liftBlocks]
  have row (r : ℕ) :
      (∑ j ∈ range d,if d*(a:ZMod Q).val*(r+Q*j) ≡ d*K [MOD d*Q] then
        ZMod.stdAddChar (((p*(d*(a:ZMod Q).val):ℕ)+n*(r+Q*j:ℕ):ℤ):ZMod (d*Q)) else 0) =
      if (r:ZMod Q)=r0 then
        (if (d:ℤ) ∣ n then (d:ℂ)*ZMod.stdAddChar (((p*(d*(a:ZMod Q).val):ℕ)+n*r:ℤ):ZMod (d*Q)) else 0)
      else 0 := by
    simp_rw [crit]
    split_ifs with h hn
    · simpa only [Nat.cast_add,Nat.cast_mul,mul_add,←mul_assoc,←add_assoc,ite_eq_left hn] using
        sumLifts d Q n ((p*(d*(a:ZMod Q).val):ℕ)+n*r)
    · simpa only [Nat.cast_add,Nat.cast_mul,mul_add,←mul_assoc,←add_assoc,ite_eq_right hn] using
        sumLifts d Q n ((p*(d*(a:ZMod Q).val):ℕ)+n*r)
    · simp
  simp_rw [row]
  have single (r : ℕ) (hr : r ∈ range Q) : (r:ZMod Q)=r0 ↔ r=r0.val := by
    constructor
    · intro e; exact (ZMod.val_natCast_of_lt (mem_range.mp hr)).symm.trans (congrArg ZMod.val e)
    · rintro rfl; simp
  rw [sum_congr rfl (fun r hr => if_congr (single r hr) rfl rfl)]
  simp only [sum_ite_eq',mem_range,ZMod.val_lt,ite_true]
  split_ifs with hn
  · obtain ⟨t,ht⟩ := hn
    have divt : n/(d:ℤ)=t := by rw [ht,Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne d)]
    rw [divt,ht]
    congr 1
    have e := scaledCharacter d Q ((p:ℤ)*(a:ZMod Q).val+t*r0.val)
    convert e using 1
    · congr 2; push_cast; ring
    · push_cast; simp [r0]; ring
  · rfl

private theorem gcdRows (d Q : ℕ) [NeZero d] [NeZero Q] (F : ℕ → ℂ) :
    (∑ u ∈ (range (d*Q)).filter (fun u => (d*Q).gcd u=d),F u) =
      ∑ a : (ZMod Q)ˣ,F (d*(a:ZMod Q).val) := by
  symm
  apply sum_bij (fun (a : (ZMod Q)ˣ) _ => d*(a:ZMod Q).val)
  · intro a _
    have cop : Q.Coprime (a:ZMod Q).val := ((ZMod.unitsEquivCoprime a).property).symm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (NeZero.pos d)),
      by rw [Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]⟩
  · intro a _ b _ e
    apply Units.ext
    simpa using congrArg (fun n : ℕ => (n:ZMod Q)) (Nat.eq_of_mul_eq_mul_left (NeZero.pos d) e)
  · intro u hu
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    have hdiv : d ∣ u := h₂ ▸ Nat.gcd_dvd_right _ _
    obtain ⟨b,rfl⟩ := hdiv
    have hlt := (Nat.mul_lt_mul_left (NeZero.pos d)).mp (mem_range.mp h₁)
    rw [Nat.gcd_mul_left] at h₂
    have hc : Q.Coprime b := (Nat.mul_eq_left (NeZero.ne d)).mp h₂
    exact ⟨ZMod.unitOfCoprime b hc.symm,mem_univ _,by rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hlt]⟩
  · intro _ _; rfl

noncomputable def integerEstKloosterman (q : ℕ) (m n : ℤ) : ℂ :=
  if h : q=0 then 0 else
    letI : NeZero q := ⟨h⟩
    estKloosterman (m:ZMod q) (n:ZMod q)

private theorem selbergLayer (q d p k : ℕ) [NeZero q] (n : ℤ) (hd : d ∣ q) :
    (∑ u ∈ (range q).filter (fun u => q.gcd u=d),selbergRow q p k n u)=
      if d∣k ∧ (d:ℤ)∣n then
        (d:ℂ)*integerEstKloosterman (q/d) p ((k/d:ℕ)*(n/d))
      else 0 := by
  obtain ⟨Q,hQ⟩ := hd
  subst q
  have hd0 : d≠0 := left_ne_zero_of_mul (NeZero.ne (d*Q))
  have hQ0 : Q≠0 := right_ne_zero_of_mul (NeZero.ne (d*Q))
  let : NeZero d := ⟨hd0⟩
  let : NeZero Q := ⟨hQ0⟩
  rw [gcdRows,Nat.mul_div_cancel_left Q (NeZero.pos d)]
  by_cases hk : d∣k
  · obtain ⟨K,rfl⟩ := hk
    simp_rw [liftShift]
    rw [Nat.mul_div_cancel_left K (NeZero.pos d)]
    by_cases hn : (d:ℤ)∣n
    · simp only [hn,ite_true,dvd_mul_right,and_self]
      rw [integerEstKloosterman,dite_eq_right hQ0,estKloosterman,mul_sum]
      apply sum_congr rfl
      intro a _
      congr 2
      push_cast
      ring
    · simp [hn]
  · simp only [hk,false_and,ite_false]
    exact sum_eq_zero (fun a _ => absentShift d Q p k (a:ZMod Q).val n hk)

theorem est_shift_selberg {q : ℕ} [NeZero q] (p k : ℕ) (n : ℤ) (hp : p.Coprime q) :
    estKloosterman ((p:ZMod q)*(k:ZMod q)) (n:ZMod q) =
      ∑ d ∈ q.divisors,if d∣k ∧ (d:ℤ)∣n then
        (d:ℂ)*integerEstKloosterman (q/d) p ((k/d:ℕ)*(n/d))
      else 0 := by
  classical
  let P := ZMod.unitOfCoprime p hp
  have orig := est_shift_product_fibers P (k:ZMod q) (n:ZMod q)
  rw [show (P:ZMod q)=(p:ZMod q) from ZMod.coe_unitOfCoprime _ _] at orig
  rw [orig,sum_comm,allResidues]
  have row (a : ℕ) :
      (∑ v : ZMod q,if v*(a:ZMod q)=(k:ZMod q) then ZMod.stdAddChar ((p:ZMod q)*(a:ZMod q)+(n:ZMod q)*v) else 0) =
      selbergRow q p k n a := by
    rw [allResidues,selbergRow]
    apply sum_congr rfl
    intro b _
    simp only [mul_comm (b:ZMod q),←Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
    split_ifs <;> simp
  simp_rw [row]
  have hm (u : ℕ) (_ : u ∈ range q) : q.gcd u ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,NeZero.ne q⟩
  rw [←sum_fiberwise_of_maps_to hm (selbergRow q p k n)]
  exact sum_congr rfl (fun d hd => selbergLayer q d p k n (Nat.dvd_of_mem_divisors hd))

def selbergPairs (d : ℕ) (S : Finset (ℕ × ℤ)) : Finset (ℕ × ℤ) :=
  S.filter (fun z => d∣z.1 ∧ (d:ℤ)∣z.2)

def reducedProduct (d : ℕ) (z : ℕ × ℤ) : ℤ := ((z.1/d:ℕ):ℤ)*(z.2/d)

noncomputable def selbergCoefficient (d : ℕ) (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑ z ∈ (selbergPairs d S).filter (fun z => reducedProduct d z=j),w z

theorem card_selberg_product (d : ℕ) (S : Finset (ℕ × ℤ)) {j : ℤ} (hj : j≠0) :
    ((selbergPairs d S).filter (fun z => reducedProduct d z=j)).card ≤ j.natAbs.divisors.card := by
  classical
  apply card_le_card_of_injOn (fun z : ℕ × ℤ => z.1/d)
  · intro a ha
    obtain ⟨_,eq⟩ := mem_filter.mp ha
    apply Nat.mem_divisors.mpr
    refine ⟨?_,Int.natAbs_ne_zero.mpr hj⟩
    rw [←eq,reducedProduct,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  · intro a ha b hb h
    obtain ⟨aS,ea⟩ := mem_filter.mp ha
    obtain ⟨bS,eb⟩ := mem_filter.mp hb
    have ha' := (mem_filter.mp aS).2
    have hb' := (mem_filter.mp bS).2
    change a.1/d=b.1/d at h
    have x : (a.1/d:ℕ)≠0 := by
      intro e; apply hj; rw [←ea,reducedProduct,e]; simp
    have hab : a.1=b.1 := by
      rw [←Nat.div_mul_cancel ha'.1,←Nat.div_mul_cancel hb'.1,h]
    have hab' : a.2=b.2 := by
      have e := ea.trans eb.symm
      simp only [reducedProduct] at e
      rw [←hab] at e
      have y : a.2/(d:ℤ)=b.2/(d:ℤ) :=
        mul_left_cancel₀ (by exact_mod_cast x : ((a.1/d:ℕ):ℤ)≠0) e
      rw [←Int.ediv_mul_cancel ha'.2,←Int.ediv_mul_cancel hb'.2,y]
    exact Prod.ext hab hab'

theorem selbergCoefficient_energy (d : ℕ) (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ)
    (T : Finset ℤ) (D : ℝ) (hD : 0≤D)
    (hT : ∀ j∈T,j≠0 ∧ (j.natAbs.divisors.card:ℝ)≤D) :
    (∑ j∈T,‖selbergCoefficient d S w j‖^2) ≤ D*∑ z∈selbergPairs d S,‖w z‖^2 := by
  classical
  let A := selbergPairs d S
  let fiber (j : ℤ) := A.filter (fun z => reducedProduct d z=j)
  have bound (j : ℤ) (hj : j∈T) : ‖selbergCoefficient d S w j‖^2 ≤ D*∑ z∈fiber j,‖w z‖^2 := by
    obtain ⟨nz,cap⟩ := hT j hj
    have card : ((fiber j).card:ℝ) ≤ D := (Nat.cast_le.mpr (card_selberg_product d S nz)).trans cap
    calc
      _ ≤ (∑ z∈fiber j,‖w z‖)^2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((fiber j).card:ℝ)*∑ z∈fiber j,‖w z‖^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by gcongr
  refine (sum_le_sum bound).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hD
  simp only [fiber,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  simp only [sum_ite_eq]
  split_ifs <;> first | rfl | positivity

end YoungWu

open Finset

namespace YoungWu

private theorem natAbs_divisor {d : ℕ} {n : ℤ} (h : (d : ℤ) ∣ n) : d ∣ n.natAbs := by
  simpa using Int.natAbs_dvd_natAbs.mpr h

theorem selberg_rectangle_card (d F J : ℕ) (S : Finset (ℕ × ℤ)) (signs : Finset Bool)
    (hd : 0<d) (hS : ∀ z∈S, z.1∈Icc 1 F ∧ z.2.natAbs∈Icc 1 J)
    (hs : ∀ z∈S, decide (z.2<0)∈signs) :
    (selbergPairs d S).card ≤ (F/d)*(J/d)*signs.card := by
  classical
  let box := ((Icc 1 (F/d)) ×ˢ (Icc 1 (J/d))) ×ˢ signs
  let index (z : ℕ × ℤ) := ((z.1/d,z.2.natAbs/d),decide (z.2<0))
  have hc : (selbergPairs d S).card ≤ box.card := by
    apply card_le_card_of_injOn index
    · intro z hz
      obtain ⟨hm,hk,hn⟩ := mem_filter.mp hz
      obtain ⟨hF,hJ⟩ := hS z hm
      have member {a B : ℕ} (h : a∈Icc 1 B) (ha : d∣a) : a/d ∈ Icc 1 (B/d) := by
        obtain ⟨alo,ahi⟩ := mem_Icc.mp h
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd alo ha) hd,Nat.div_le_div_right ahi⟩
      exact mem_product.mpr ⟨mem_product.mpr ⟨member hF hk,member hJ (natAbs_divisor hn)⟩,hs z hm⟩
    · intro x hx y hy he
      obtain ⟨_,hx₁,hx₂⟩ := mem_filter.mp hx
      obtain ⟨_,hy₁,hy₂⟩ := mem_filter.mp hy
      have e₁ : x.1/d=y.1/d := congrArg (fun t => t.1.1) he
      have e₂ : x.2.natAbs/d=y.2.natAbs/d := congrArg (fun t => t.1.2) he
      have e₃ : decide (x.2<0)=decide (y.2<0) := congrArg Prod.snd he
      have k : x.1=y.1 := by
        rw [←Nat.div_mul_cancel hx₁,←Nat.div_mul_cancel hy₁,e₁]
      have n : x.2.natAbs=y.2.natAbs := by
        rw [←Nat.div_mul_cancel (natAbs_divisor hx₂),←Nat.div_mul_cancel (natAbs_divisor hy₂),e₂]
      apply Prod.ext k
      rcases Int.natAbs_eq_natAbs_iff.mp n with eq|eq
      · exact eq
      · by_cases sx : x.2<0 <;> by_cases sy : y.2<0 <;> simp [sx,sy] at e₃ <;> omega
  simpa [box,Nat.card_Icc] using hc

theorem selberg_rectangle_energy_signs (d F J : ℕ) (S : Finset (ℕ × ℤ))
    (w : ℕ × ℤ → ℂ) (W : ℝ) (signs : Finset Bool) (hd : 0<d)
    (hS : ∀ z∈S, z.1∈Icc 1 F ∧ z.2.natAbs∈Icc 1 J) (hs : ∀ z∈S, decide (z.2<0)∈signs)
    (hw : ∀ z∈S, ‖w z‖≤W) :
    (∑ z∈selbergPairs d S, ‖w z‖^2) ≤ (signs.card:ℝ)*((F:ℝ)/d)*((J:ℝ)/d)*W^2 := by
  calc
    _ ≤ ∑ _z∈selbergPairs d S,W^2 := by
      apply sum_le_sum
      intro z hz
      exact pow_le_pow_left₀ (norm_nonneg _) (hw z (mem_filter.mp hz).1) _
    _ = ((selbergPairs d S).card:ℝ)*W^2 := by simp
    _ ≤ (((F/d:ℕ):ℝ)*((J/d:ℕ):ℝ)*(signs.card:ℝ))*W^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast selberg_rectangle_card d F J S signs hd hS hs
    _ ≤ (((F:ℝ)/d)*((J:ℝ)/d)*(signs.card:ℝ))*W^2 := by
      gcongr <;> exact Nat.cast_div_le
    _ = _ := by ring

theorem selberg_rectangle_energy (d F J : ℕ) (S : Finset (ℕ × ℤ))
    (w : ℕ × ℤ → ℂ) (W : ℝ) (hd : 0<d)
    (hS : ∀ z∈S, z.1∈Icc 1 F ∧ z.2.natAbs∈Icc 1 J)
    (hw : ∀ z∈S, ‖w z‖≤W) :
    (∑ z∈selbergPairs d S, ‖w z‖^2) ≤ 2*((F:ℝ)/d)*((J:ℝ)/d)*W^2 := by
  simpa using selberg_rectangle_energy_signs d F J S w W univ hd hS (fun _ _ => mem_univ _) hw

theorem selberg_dyadic_rectangle_energy (d : ℕ) (F J : ℝ) (S : Finset (ℕ × ℤ))
    (w : ℕ × ℤ → ℂ) (W : ℝ) (hd : 0<d) (hF : 0≤F) (hJ : 0≤J)
    (hS : ∀ z∈S, (z.1:ℝ)∈Set.Ioc F (2*F) ∧ (z.2.natAbs:ℝ)∈Set.Ioc J (2*J))
    (hw : ∀ z∈S, ‖w z‖≤W) :
    (∑ z∈selbergPairs d S, ‖w z‖^2) ≤ 8*F*J/(d:ℝ)^2*W^2 := by
  have fpos : 0≤2*F := by positivity
  have jpos : 0≤2*J := by positivity
  have ends (z : ℕ × ℤ) (hz : z∈S) :
      z.1∈Icc 1 ⌊2*F⌋₊ ∧ z.2.natAbs∈Icc 1 ⌊2*J⌋₊ := by
    obtain ⟨f,j⟩ := hS z hz
    obtain ⟨f₁,f₂⟩ := f
    obtain ⟨j₁,j₂⟩ := j
    have a : 0<z.1 := by exact_mod_cast hF.trans_lt f₁
    have b : 0<z.2.natAbs := by exact_mod_cast hJ.trans_lt j₁
    exact ⟨mem_Icc.mpr ⟨a,Nat.le_floor f₂⟩,mem_Icc.mpr ⟨b,Nat.le_floor j₂⟩⟩
  refine (selberg_rectangle_energy d _ _ S w W hd ends hw).trans ?_
  calc
    _ ≤ 2*((2*F)/(d:ℝ))*((2*J)/(d:ℝ))*W^2 := by
      gcongr <;> first | exact Nat.floor_le fpos | exact Nat.floor_le jpos
    _ = _ := by ring

end YoungWu

namespace YoungWu

end YoungWu

open Complex Finset
namespace YoungWu

noncomputable def selbergProductScale (F J : ℝ) (d : ℕ) := max (1/2:ℝ) (F*J/(d:ℝ)^2)

private theorem product_exact (d : ℕ) (S : Finset (ℕ × ℤ)) {z : ℕ × ℤ} (hz : z∈selbergPairs d S) :
    d^2*(reducedProduct d z).natAbs=z.1*z.2.natAbs := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
  have m := Nat.div_mul_cancel h₁
  have n := congrArg Int.natAbs (Int.ediv_mul_cancel h₂)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at n
  simp only [reducedProduct,Int.natAbs_mul,Int.natAbs_natCast]
  calc
    _ = (z.1/d*d)*((z.2/(d:ℤ)).natAbs*d) := by ring
    _ = _ := by rw [m,n]

theorem projected_product_bands (d : ℕ) (hd : 0<d) (F J : ℝ) (hF : 0≤F) (hJ : 0≤J)
    (S : Finset (ℕ × ℤ)) (hs : ∀ z∈S,(z.1:ℝ)∈Set.Ioc F (2*F) ∧ (z.2.natAbs:ℝ)∈Set.Ioc J (2*J)) :
    ∀ j∈(selbergPairs d S).image (reducedProduct d),
      selbergProductScale F J d<(j.natAbs:ℝ) ∧ (j.natAbs:ℝ)≤4*selbergProductScale F J d := by
  intro j hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
  obtain ⟨hzf,hzj⟩ := hs z (mem_filter.mp hz).1
  have eq : (d:ℝ)^2*((reducedProduct d z).natAbs:ℝ)=(z.1:ℝ)*(z.2.natAbs:ℝ) := by exact_mod_cast product_exact d S hz
  have dp : 0<(d:ℝ)^2 := by positivity
  have lo : F*J<(z.1:ℝ)*(z.2.natAbs:ℝ) := (mul_le_mul_of_nonneg_left hzj.1.le hF).trans_lt (mul_lt_mul_of_pos_right hzf.1 (hJ.trans_lt hzj.1))
  have hi := mul_le_mul hzf.2 hzj.2 (Nat.cast_nonneg _) (by linarith)
  have jl : F*J/(d:ℝ)^2<((reducedProduct d z).natAbs:ℝ) := (div_lt_iff₀ dp).mpr (by linarith)
  have jpos : 0<(reducedProduct d z).natAbs := by
    exact_mod_cast (lt_of_le_of_lt (div_nonneg (mul_nonneg hF hJ) dp.le) jl)
  have jp : (1:ℝ)≤(reducedProduct d z).natAbs := by exact_mod_cast jpos
  unfold selbergProductScale
  constructor
  · exact max_lt (by linarith) jl
  · calc
      _ ≤ 4*(F*J/(d:ℝ)^2) := by rw [←mul_div_assoc]; apply (le_div_iff₀ dp).mpr; nlinarith only [eq,hi]
      _ ≤ _ := by gcongr;exact le_max_right ..

private theorem outsideCoefficient (d : ℕ) (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ) (j : ℤ)
    (hj : j∉(selbergPairs d S).image (reducedProduct d)) : selbergCoefficient d S w j=0 := by
  unfold selbergCoefficient
  apply sum_eq_zero
  intro z hz
  exact (hj (mem_image.mpr ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)).elim

theorem selberg_split_bands (d : ℕ) (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ) (K : ℤ → ℂ)
    (B : ℝ) (hB : 1/2≤B) (support : ∀ j∈(selbergPairs d S).image (reducedProduct d),
      B<(j.natAbs:ℝ) ∧ (j.natAbs:ℝ)≤4*B) :
    (∑ j∈(selbergPairs d S).image (reducedProduct d),selbergCoefficient d S w j*K j)=
      ∑ b∈({-1,1}:Finset ℤ),((∑ n∈Ioc ⌊B⌋₊ ⌊2*B⌋₊,selbergCoefficient d S w (b*n)*K (b*n))+
        ∑ n∈Ioc ⌊2*B⌋₊ ⌊2*(2*B)⌋₊,selbergCoefficient d S w (b*n)*K (b*n)) := by
  classical
  let A := (selbergPairs d S).image (reducedProduct d)
  let U := Ioc ⌊B⌋₊ ⌊4*B⌋₊
  let V := ({-1,1}:Finset ℤ) ×ˢ U
  let f (z : ℤ × ℕ) := z.1*(z.2:ℤ)
  have pos (n : ℕ) (hn : n∈U) : 0<n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
  have sub : A ⊆ V.image f := by
    intro j hj
    obtain ⟨lo,hi⟩ := support j hj
    have mem : j.natAbs∈U := mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr lo,(Nat.le_floor_iff (by linarith)).mpr hi⟩
    by_cases h : 0≤j
    · exact mem_image.mpr ⟨(1,j.natAbs),mem_product.mpr ⟨by simp,mem⟩,by simp [f,abs_of_nonneg h]⟩
    · exact mem_image.mpr ⟨(-1,j.natAbs),mem_product.mpr ⟨by simp,mem⟩,by simp [f,abs_of_neg (lt_of_not_ge h)]⟩
  have inj : Set.InjOn f V := by
    rintro ⟨a,m⟩ ha ⟨b,n⟩ hb e
    obtain ⟨aS,hm⟩ := mem_product.mp ha
    obtain ⟨bS,hn⟩ := mem_product.mp hb
    have mp : 0<(m:ℤ) := by exact_mod_cast pos m hm
    have np : 0<(n:ℤ) := by exact_mod_cast pos n hn
    simp only [mem_insert,mem_singleton] at aS bS
    rcases aS with rfl|rfl <;> rcases bS with rfl|rfl <;> simp [f] at e ⊢ <;> omega
  rw [sum_subset sub (by intro j _ hj;rw [outsideCoefficient d S w j hj,zero_mul]),sum_image inj,sum_product]
  apply sum_congr rfl
  intro b _
  have h1 : ⌊B⌋₊≤⌊2*B⌋₊ := Nat.floor_mono (by linarith)
  have h2 : ⌊2*B⌋₊≤⌊2*(2*B)⌋₊ := Nat.floor_mono (by linarith)
  dsimp only [U,f]
  rw [show (4:ℝ)*B=2*(2*B) by ring,←Ioc_union_Ioc_eq_Ioc h1 h2,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]

end YoungWu

open Complex Finset
namespace YoungWu

noncomputable def selbergModulusWindow (H t : ℝ) (c : ℕ) : ℂ :=
  (dyadicWindow ((c:ℝ)/H):ℂ)*exp (2*(Real.pi:ℂ)*I*((t*((c:ℝ)/H):ℝ):ℂ))

noncomputable def selbergModulusKernel (p : ℕ) (H t : ℝ) (j : ℤ) : ℂ :=
  ∑ i∈range ⌈(5/2:ℝ)*H⌉₊,selbergModulusWindow H t (i+1)*integerEstKloosterman (i+1) p j

private theorem window_cutoff (H t : ℝ) (hh : 0<H) (c : ℕ) (hc : selbergModulusWindow H t c≠0) :
    (c:ℝ)<2*H := by
  have h : dyadicWindow ((c:ℝ)/H)≠0 := by
    intro e; exact hc (by simp [selbergModulusWindow,e])
  exact (div_lt_iff₀ hh).mp (window_support h).2

private theorem window_range (H t : ℝ) (hh : 0<H) (L : ℕ)
    (cut : ∀ c,selbergModulusWindow H t c≠0 → c≤L) (f : ℕ → ℂ) :
    (∑ c∈Icc 1 L,selbergModulusWindow H t c*f c)=
      ∑ i∈range ⌈(5/2:ℝ)*H⌉₊,selbergModulusWindow H t (i+1)*f (i+1) := by
  let N := ⌈(5/2:ℝ)*H⌉₊
  have cutN (c : ℕ) (hc : selbergModulusWindow H t c≠0) : c≤N := by
    have e := window_cutoff H t hh c hc
    have ceil := Nat.le_ceil ((5/2:ℝ)*H)
    exact_mod_cast (show (c:ℝ)≤(N:ℝ) by dsimp only [N]; linarith)
  let U := Icc 1 (max L N)
  have up (B : ℕ) (hB : B ≤ max L N) (bound : ∀ c,selbergModulusWindow H t c≠0 → c≤B) :
      (∑ c∈Icc 1 B,selbergModulusWindow H t c*f c)=∑ c∈U,selbergModulusWindow H t c*f c := by
    apply sum_subset (Icc_subset_Icc_right hB)
    intro c hc h
    by_cases e : selbergModulusWindow H t c=0
    · rw [e,zero_mul]
    · exact (h (mem_Icc.mpr ⟨(mem_Icc.mp hc).1,bound c e⟩)).elim
  rw [up L (le_max_left ..) cut,←up N (le_max_right ..) cutN]
  symm
  apply sum_bij (fun i _ => i+1)
  · intro i hi; exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
  · intro i _ j _ h; omega
  · intro c hc; obtain ⟨h₁,h₂⟩ := mem_Icc.mp hc; exact ⟨c-1,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

private theorem reducedWindow (d : ℕ) (H t : ℝ) (hd : 0<d) (c : ℕ) :
    selbergModulusWindow H t (d*c)=selbergModulusWindow (H/d) t c := by
  have h : ((d*c:ℕ):ℝ)/H=(c:ℝ)/(H/d) := by push_cast; rw [div_div_eq_mul_div]; ring
  simp only [selbergModulusWindow,h]

end YoungWu

namespace YoungWu

theorem selberg_modulation_shape {p h j A : ℝ} (hp : 1 ≤ p) (hh : 0 < h)
    (hj : 1 / 2 ≤ j) (hA : 0 ≤ A) :
    (1 + h / (Real.sqrt p * Real.sqrt (max j 1))) ^ (1/2:ℝ) *
      (h^2*A/(h+Real.sqrt (p*j))) *
      Real.sqrt (1+p*j/h^2+Real.sqrt p) * Real.sqrt (1+p*j/h^2+j) ≤
      8 * A * (1+h/Real.sqrt p) * (Real.sqrt (p*j)+h*Real.sqrt (Real.sqrt p)) := by
  let X := Real.sqrt (p*j)/h
  let U := h/Real.sqrt p
  let Z := Real.sqrt (Real.sqrt p)
  let W := Real.sqrt (max j 1)
  have pp := zero_lt_one.trans_le hp
  have jp : 0 < j := by linarith
  have sp : 0 < Real.sqrt p := Real.sqrt_pos.mpr pp
  have xp : 0 < X := div_pos (Real.sqrt_pos.mpr (mul_pos pp jp)) hh
  have up : 0 < U := div_pos hh sp
  have zp : 1 ≤ Z := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hp)
  have wp : 1 ≤ W := Real.one_le_sqrt.mpr (le_max_right ..)
  have wpos := zero_lt_one.trans_le wp
  have xpow : X^2 = p*j/h^2 := by dsimp only [X]; rw [div_pow,Real.sq_sqrt (mul_pos pp jp).le]
  have zpow : Z^2 = Real.sqrt p := Real.sq_sqrt sp.le
  have wpow : W^2 = max j 1 := Real.sq_sqrt (le_trans zero_le_one (le_max_right ..))
  have hx : h*X = Real.sqrt (p*j) := by dsimp only [X]; field_simp
  have ux : U*X = Real.sqrt j := by
    dsimp only [U,X]
    rw [Real.sqrt_mul pp.le]
    field_simp
  have sjw : Real.sqrt j ≤ W := Real.sqrt_le_sqrt (le_max_left ..)
  have wu : W ≤ 2*(U*X) := by
    rw [ux]
    have hj' : max j 1 ≤ 4*j := max_le (by linarith) (by linarith)
    nlinarith only [wpow,hj',Real.sq_sqrt jp.le,Real.sqrt_nonneg j,wpos]
  have two : Real.sqrt (1+p*j/h^2+Real.sqrt p) ≤ X+2*Z := by
    rw [←xpow,Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith only [zpow,zp,sq_nonneg (Z-1),mul_nonneg xp.le (zero_le_one.trans zp)]
  have three : Real.sqrt (1+p*j/h^2+j) ≤ X+2*W := by
    rw [←xpow,Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith only [wpow,le_max_left j 1,wp,sq_nonneg (W-1),mul_nonneg xp.le wpos.le]
  have one : (1+h/(Real.sqrt p*W))^(1/2:ℝ) ≤ 1+U/W := by
    rw [←div_div,←Real.sqrt_eq_rpow]
    change Real.sqrt (1+U/W) ≤ 1+U/W
    exact Real.sqrt_le_self_iff.mpr (Or.inr (by have := div_nonneg up.le wpos.le; linarith))
  have cross : (U/W)*X ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one wpos,ux]
    exact sjw
  have envelope : (1+U/W)*(X+2*W) ≤ 4*(1+U)*(1+X) := by
    have cancel : (U/W)*W=U := div_mul_cancel₀ U wpos.ne'
    nlinarith only [cross,wu,cancel,up.le,xp.le,mul_nonneg up.le xp.le]
  have xn : 0 < 1+X := by linarith
  have hz : 0 ≤ X+2*Z := by positivity
  calc
    _ ≤ (1+U/W)*(h^2*A/(h+Real.sqrt (p*j)))*(X+2*Z)*(X+2*W) := by gcongr
    _ = h*A*(X+2*Z)*((1+U/W)*(X+2*W))/(1+X) := by rw [←hx]; field_simp
    _ ≤ h*A*(X+2*Z)*(4*(1+U)*(1+X))/(1+X) := by gcongr
    _ = 4*A*(1+U)*(h*X+2*h*Z) := by field_simp
    _ ≤ 8*A*(1+U)*(Real.sqrt (p*j)+h*Z) := by
      rw [←hx]
      nlinarith only [mul_nonneg (mul_nonneg hA (show 0 ≤ 1+U by positivity)) (mul_nonneg hh.le xp.le)]

theorem selberg_modulation_shape_divisor {p H j d B A : ℝ}
    (hp : 1 ≤ p) (hH : 0 < H) (hd : 0 < d) (hj : 1/2 ≤ j)
    (hB : j*d^2 ≤ B) (hA : 0 ≤ A) :
    let h := H/d
    (1+h/(Real.sqrt p*Real.sqrt (max j 1)))^(1/2:ℝ) *
      (h^2*A/(h+Real.sqrt (p*j))) *
      Real.sqrt (1+p*j/h^2+Real.sqrt p) * Real.sqrt (1+p*j/h^2+j) ≤
      8*A/d*(1+H/(d*Real.sqrt p))*(Real.sqrt (p*B)+H*Real.sqrt (Real.sqrt p)) := by
  dsimp only
  have pp := zero_lt_one.trans_le hp
  have jp : 0≤j := by linarith
  have scaled : Real.sqrt (p*j)*d ≤ Real.sqrt (p*B) := by
    calc
      _ = Real.sqrt ((p*j)*d^2) := by rw [Real.sqrt_mul (mul_nonneg pp.le jp),Real.sqrt_sq hd.le]
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB pp.le)
  have jcap := (le_div_iff₀ hd).mpr scaled
  calc
    _ ≤ 8*A*(1+(H/d)/Real.sqrt p)*(Real.sqrt (p*j)+(H/d)*Real.sqrt (Real.sqrt p)) :=
      selberg_modulation_shape hp (div_pos hH hd) hj hA
    _ ≤ 8*A*(1+(H/d)/Real.sqrt p)*(Real.sqrt (p*B)/d+(H/d)*Real.sqrt (Real.sqrt p)) := by gcongr
    _ = _ := by rw [div_div]; ring

theorem selberg_weighted_shape_divisor {p H j d B A E : ℝ}
    (hp : 1≤p) (hH : 0<H) (hd : 0<d) (hj : 1/2≤j)
    (hB : j*d^2≤B) (hA : 0≤A) (hE : A≤E/d) :
    let h := H/d
    d*((1+h/(Real.sqrt p*Real.sqrt (max j 1)))^(1/2:ℝ) *
      (h^2*A/(h+Real.sqrt (p*j))) *
      Real.sqrt (1+p*j/h^2+Real.sqrt p) * Real.sqrt (1+p*j/h^2+j)) ≤
      8*E*(Real.sqrt (p*B)+H*Real.sqrt (Real.sqrt p))*(1/d+(H/Real.sqrt p)/d^2) := by
  dsimp only
  have step := selberg_modulation_shape_divisor hp hH hd hj hB hA
  dsimp only at step
  calc
    _ ≤ d*(8*A/d*(1+H/(d*Real.sqrt p))*(Real.sqrt (p*B)+H*Real.sqrt (Real.sqrt p))) :=
      mul_le_mul_of_nonneg_left step hd.le
    _ ≤ d*(8*(E/d)/d*(1+H/(d*Real.sqrt p))*(Real.sqrt (p*B)+H*Real.sqrt (Real.sqrt p))) := by gcongr
    _ = _ := by field_simp <;> ring

end YoungWu

open Complex Finset
namespace YoungWu

end YoungWu

open Complex Finset
namespace YoungWu

noncomputable def selbergSignedBand (p d : ℕ) (h t : ℝ) (S : Finset (ℕ × ℤ))
    (w : ℕ × ℤ → ℂ) (b : ℤ) (B : ℝ) : ℂ :=
  ∑ n∈Ioc ⌊B⌋₊ ⌊2*B⌋₊,selbergCoefficient d S w (b*n)*selbergModulusKernel p h t (b*n)

noncomputable def selbergLayerSum (p d : ℕ) (H t : ℝ) (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ) : ℂ :=
  (d:ℂ)*∑ j∈(selbergPairs d S).image (reducedProduct d),selbergCoefficient d S w j*selbergModulusKernel p (H/d) t j

theorem selberg_small_layer (p d : ℕ) (H t F J : ℝ) (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ)
    (hd : 0<d) (hf : 0≤F) (hj : 0≤J) (hs : ∀ z∈S,(z.1:ℝ)∈Set.Ioc F (2*F) ∧ (z.2.natAbs:ℝ)∈Set.Ioc J (2*J))
    (L : ℝ) (hl : 0≤L)
    (band : ∀ b : ℤ,b=1 ∨ b= -1 → ∀ B : ℝ,1/2≤B → B*(d:ℝ)^2≤4*F*J →
      (d:ℝ)*‖selbergSignedBand p d (H/d) t S w b B‖≤L) :
    ‖selbergLayerSum p d H t S w‖≤4*L := by
  classical
  let A := (selbergPairs d S).image (reducedProduct d)
  let B := selbergProductScale F J d
  by_cases empty : A=∅
  · change ‖(d:ℂ)*∑ j∈A,_‖≤4*L; simp [empty,hl]
  obtain ⟨j,hm⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨z,hz,ez⟩ := mem_image.mp hm
  have dp : 0<(d:ℝ)^2 := by positivity
  have bd0 := projected_product_bands d hd F J hf hj S hs
  have low : 1/2≤B := le_max_left ..
  have existsProduct : ∃ z∈selbergPairs d S,True := ⟨z,hz,trivial⟩
  have bd : 2*B*(d:ℝ)^2≤4*F*J := by
    obtain ⟨_,x,y⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := hs z (mem_filter.mp hz).1
    have xpos : 0<z.1 := by exact_mod_cast (hf.trans_lt hx.1)
    have ypos : 0<z.2.natAbs := by exact_mod_cast (hj.trans_lt hy.1)
    have yn : d∣z.2.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr y
    have a : (d:ℝ)≤z.1 := by exact_mod_cast Nat.le_of_dvd xpos x
    have c : (d:ℝ)≤z.2.natAbs := by exact_mod_cast Nat.le_of_dvd ypos yn
    have dc : (d:ℝ)*(d:ℝ)≤(2*F)*(2*J) := mul_le_mul (a.trans hx.2) (c.trans hy.2) (by positivity) (by linarith)
    dsimp only [B,selbergProductScale]
    rcases le_total (1/2:ℝ) (F*J/(d:ℝ)^2) with e|e
    · rw [max_eq_right e]
      have cancel := div_mul_cancel₀ (F*J) dp.ne'
      nlinarith [mul_nonneg hf hj]
    · rw [max_eq_left e];nlinarith
  unfold selbergLayerSum
  rw [selberg_split_bands d S w _ B low bd0]
  change ‖(d:ℂ)* ∑ b∈({-1,1}:Finset ℤ),(selbergSignedBand p d (H/d) t S w b B+selbergSignedBand p d (H/d) t S w b (2*B))‖≤4*L
  rw [mul_sum]
  calc
    _ ≤ ∑ b∈({-1,1}:Finset ℤ),‖(d:ℂ)*(selbergSignedBand p d (H/d) t S w b B+selbergSignedBand p d (H/d) t S w b (2*B))‖ := norm_sum_le _ _
    _ ≤ ∑ _∈({-1,1}:Finset ℤ),2*L := by
      apply sum_le_sum;intro b hb
      have sign : b=1 ∨ b= -1 := by simpa [or_comm] using hb
      rw [mul_add]
      apply (norm_add_le ..).trans
      simp only [norm_mul,Complex.norm_natCast]
      linarith [band b sign B low (by nlinarith [mul_nonneg (show 0≤B by linarith) dp.le]),
        band b sign (2*B) (by linarith) bd]
    _ = _ := by norm_num;ring

private theorem reciprocal_sum (N : ℕ) (u : ℝ) (hu : 0≤u) :
    (∑ d∈Icc 1 N,(1/(d:ℝ)+u/(d:ℝ)^2))≤(1+u)*(1+Real.log N) := by
  have h := harmonic_le_one_add_log N
  have h1 : (∑ d∈Icc 1 N,1/(d:ℝ))≤1+Real.log N := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using h
  apply le_trans _ (mul_le_mul_of_nonneg_left h1 (by linarith : 0≤1+u))
  rw [mul_sum]
  apply sum_le_sum;intro d hd
  have d1 : (1:ℝ)≤d := by exact_mod_cast (mem_Icc.mp hd).1
  have eq : (1+u)*(1/(d:ℝ))=1/(d:ℝ)+u/(d:ℝ) := by ring
  rw [eq]
  gcongr
  nlinarith

end YoungWu

namespace YoungWu

end YoungWu

open Finset Complex

namespace YoungWu

end YoungWu

namespace YoungWu

end YoungWu

open Complex Finset MeasureTheory

namespace YoungWu

end YoungWu

namespace YoungWu

end YoungWu
end

-- SelbergInterior
section
open Complex Finset MeasureTheory
namespace YoungWu

open Filter Polynomial
open scoped Topology

end YoungWu

open Complex Finset MeasureTheory
namespace YoungWu

end YoungWu

open Complex Finset MeasureTheory
namespace YoungWu

end YoungWu

open Complex Finset MeasureTheory
namespace YoungWu

end YoungWu

open Complex Finset
namespace YoungWu

end YoungWu

namespace YoungWu

end YoungWu

namespace YoungWu

end YoungWu

namespace YoungWu

end YoungWu

open Complex Finset
namespace YoungWu

private theorem selberg_signed_energy {η : ℝ} (he : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ (d : ℕ) (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ)
      (J : ℝ) (b : ℤ),1/2≤J → (b=1 ∨ b= -1) →
      (∑ n∈Ioc ⌊J⌋₊ ⌊2*J⌋₊,‖selbergCoefficient d S w (b*n)‖^2) ≤
        C*(2*J)^η*∑ z∈selbergPairs d S,‖w z‖^2 := by
  obtain ⟨C,hC,tau⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow he
  refine ⟨C,hC,?_⟩
  intro d S w J b hJ hb
  let V := Ioc ⌊J⌋₊ ⌊2*J⌋₊
  let f (n : ℕ) := b*(n:ℤ)
  have hJ' : 0≤2*J := by linarith
  have hmap (j : ℤ) (hj : j∈V.image f) : j≠0 ∧ (j.natAbs.divisors.card:ℝ) ≤ C*(2*J)^η := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    have hn' := mem_Ioc.mp hn
    have n0 : n≠0 := by omega
    have nJ : (n:ℝ) ≤ 2*J := (Nat.le_floor_iff hJ').mp hn'.2
    have ab : (f n).natAbs=n := by rcases hb with rfl|rfl <;> simp [f]
    refine ⟨fun z => n0 (by rw [←ab,z]; rfl),?_⟩
    rw [ab]
    exact (tau n n0).trans (by gcongr)
  have cap : 0≤C*(2*J)^η := mul_nonneg hC.le (Real.rpow_nonneg hJ' _)
  have E := selbergCoefficient_energy d S w (V.image f) _ cap hmap
  rw [sum_image] at E
  · exact E
  · intro m _ n _ e
    dsimp [f] at e
    rcases hb with rfl|rfl <;> simpa using e

end YoungWu

namespace YoungWu

theorem selberg_level_one_all_heights {ε η : ℝ} (hε : 0<ε) (he : 0<η) :
    ∃ K C : ℝ,0<K ∧ 0<C ∧ ∀ (p d : ℕ) (H J t : ℝ) (b : ℤ) (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ),
      0<p → 1≤H → 1/2≤J → (b=1 ∨ b= -1) →
      let u (i : ℕ) := ((i+1:ℕ):ℝ)/H
      let A := Real.sqrt (C*(2*J)^η*∑ z∈selbergPairs d S,‖w z‖^2)
      ‖∑ n∈Ioc ⌊J⌋₊ ⌊2*J⌋₊,selbergCoefficient d S w (b*n)*
        ∑ i∈range ⌈(5/2:ℝ)*H⌉₊,((dyadicWindow (u i):ℂ)*exp (2*(Real.pi:ℂ)*I*((t*u i:ℝ):ℂ)))*
          estKloosterman (p:ZMod (i+1)) ((b:ZMod (i+1))*(n:ZMod (i+1)))‖ ≤
        K*(1+|t|)^7*((p:ℝ)*J*H)^ε*(1+H/(Real.sqrt p*Real.sqrt (max J 1)))^(1/2:ℝ)*
        (H^2*A/(H+Real.sqrt (p*J)))*
        Real.sqrt (1+p*J/H^2+Real.sqrt p)*Real.sqrt (1+p*J/H^2+J) := by
  let ω (x : ℝ) := (dyadicWindow x:ℂ)
  have smooth (j : ℕ) : ContDiff ℝ j ω := Complex.ofRealCLM.contDiff.comp (window_smooth j)
  have supp : Function.support ω ⊆ Set.Icc (1/2:ℝ) (5/2) := by
    intro x hx
    have h := window_support (show dyadicWindow x ≠ 0 from fun e => hx (by simp [ω,e]))
    exact ⟨h.1.le,by linarith [h.2]⟩
  obtain ⟨K,hK,blue⟩ := Conjectures.Goldbach.BlueKloostermanModulationV2 ω smooth supp ε hε
  obtain ⟨C,hC,energy⟩ := selberg_signed_energy he
  refine ⟨K,C,hK,hC,?_⟩
  intro p d H J t b S w hp hH hJ hb
  have mp : 1≤(p:ℝ) := by exact_mod_cast hp
  have Hpos : 0<H := by linarith
  have Jpos : 0<J := by linarith
  have h := blue 1 p H J t b (fun n => selbergCoefficient d S w (b*n)) (by decide) hp hH hJ hb
  dsimp only at h ⊢
  simp only [Nat.coprime_one_right_iff,ite_true,Nat.cast_one,Real.sqrt_one,mul_one,Nat.gcd_one_left,
    one_pow,div_one,one_div,ZMod.inv_one,one_mul,max_eq_left mp] at h
  refine h.trans ?_
  rw [one_div]
  gcongr
  exact energy d S w J b hJ hb

end YoungWu

open Complex Finset

namespace YoungWu

theorem selberg_weighted_spectral {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    ∃ D : ℝ, 0<D ∧ ∀ (p d : ℕ) (H j B F J W t : ℝ) (b : ℤ)
      (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ),
      0<p → 0<d → 0<H → 1≤H/(d:ℝ) → 1/2≤j → j*(d:ℝ)^2≤B →
      0≤F → 0≤J → 0≤W → (b=1 ∨ b= -1) →
      (∀ z∈S, (z.1:ℝ)∈Set.Ioc F (2*F) ∧ (z.2.natAbs:ℝ)∈Set.Ioc J (2*J)) →
      (∀ z∈S, ‖w z‖≤W) →
      let h := H/(d:ℝ)
      let u (i : ℕ) := ((i+1:ℕ):ℝ)/h
      (d:ℝ)*‖∑ n∈Ioc ⌊j⌋₊ ⌊2*j⌋₊,selbergCoefficient d S w (b*n)*
        ∑ i∈range ⌈(5/2:ℝ)*h⌉₊,
          ((dyadicWindow (u i):ℂ)*exp (2*(Real.pi:ℂ)*I*((t*u i:ℝ):ℂ)))*
          estKloosterman (p:ZMod (i+1)) ((b:ZMod (i+1))*(n:ZMod (i+1)))‖ ≤
        D*(1+|t|)^7*((p:ℝ)*B*H)^ε*(2*B)^η*W*Real.sqrt (F*J)*
          (Real.sqrt (p*B)+H*Real.sqrt (Real.sqrt p))*
          (1/(d:ℝ)+(H/Real.sqrt p)/(d:ℝ)^2) := by
  obtain ⟨K,C,hK,hC,blue⟩ := selberg_level_one_all_heights hε (show 0<2*η by positivity)
  refine ⟨8*K*Real.sqrt (8*C),by positivity,?_⟩
  intro p d H j B F J W t b S w hp hd hH hscale hj hB hF hJ hW hb hs hw
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have d1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have p1 : 1≤(p:ℝ) := by exact_mod_cast hp
  have jp : 0<j := by linarith
  have jB : j≤B := (le_mul_of_one_le_right jp.le (one_le_pow₀ d1)).trans hB
  have Bpos := jp.trans_le jB
  let h := H/(d:ℝ)
  have hpos : 0<h := div_pos hH dp
  have hle : h≤H := div_le_self hH.le d1
  let energy := ∑ z∈selbergPairs d S, ‖w z‖^2
  let A := Real.sqrt (C*(2*j)^(2*η)*energy)
  let E := Real.sqrt (8*C)*(2*B)^η*W*Real.sqrt (F*J)
  have eff := selberg_dyadic_rectangle_energy d F J S w W hd hF hJ hs hw
  have powId : (2*B)^(2*η) = ((2*B)^η)^2 := by
    rw [mul_comm (2:ℝ) η,Real.rpow_mul (by positivity)]
    norm_num
  have upperEnergy :
      C*(2*j)^(2*η)*energy ≤ C*((2*B)^η)^2*(8*F*J/(d:ℝ)^2*W^2) := by
    rw [←powId]
    gcongr
  have e0 : 0≤E := by dsimp only [E]; positivity
  have A_bound : A≤E/(d:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨div_nonneg e0 dp.le,upperEnergy.trans_eq ?_⟩
    dsimp only [E]
    rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (mul_nonneg hF hJ)]
    ring
  let shape := (1+h/(Real.sqrt p*Real.sqrt (max j 1)))^(1/2:ℝ)*
    (h^2*A/(h+Real.sqrt (p*j)))*Real.sqrt (1+p*j/h^2+Real.sqrt p)*Real.sqrt (1+p*j/h^2+j)
  let Q := Real.sqrt (p*B)+H*Real.sqrt (Real.sqrt p)
  let L := 1/(d:ℝ)+(H/Real.sqrt p)/(d:ℝ)^2
  have reduced : (d:ℝ)*shape ≤ 8*E*Q*L :=
    selberg_weighted_shape_divisor p1 hH dp hj hB (Real.sqrt_nonneg _) A_bound
  let pref := K*(1+|t|)^7*((p:ℝ)*j*h)^ε
  have pref0 : 0≤pref := by dsimp only [pref]; positivity
  have pref_le : pref≤K*(1+|t|)^7*((p:ℝ)*B*H)^ε := by
    dsimp only [pref]; gcongr
  have sumBound := blue p d h j t b S w hp hscale hj hb
  dsimp only at sumBound ⊢
  calc
    _ ≤ (d:ℝ)*(pref*shape) := by
      apply mul_le_mul_of_nonneg_left _ dp.le
      refine sumBound.trans_eq ?_
      dsimp only [pref,shape,A,energy]
      ring
    _ = pref*((d:ℝ)*shape) := by ring
    _ ≤ pref*(8*E*Q*L) := mul_le_mul_of_nonneg_left reduced pref0
    _ ≤ (K*(1+|t|)^7*((p:ℝ)*B*H)^ε)*(8*E*Q*L) := by
      apply mul_le_mul_of_nonneg_right pref_le
      dsimp only [Q,L]; positivity
    _ = _ := by dsimp only [E,Q,L]; ring

end YoungWu

open Complex Finset
namespace YoungWu

end YoungWu

open Complex Finset
namespace YoungWu

end YoungWu

open Complex Finset MeasureTheory

namespace YoungWu

end YoungWu

open Complex Finset MeasureTheory
namespace YoungWu

end YoungWu

namespace YoungWu

end YoungWu

open Complex Finset
namespace YoungWu

end YoungWu

namespace YoungWu

end YoungWu

namespace YoungWu

end YoungWu
end

-- HeckeSquareDecomposition
section
open Complex Finset
namespace YoungWu



set_option maxHeartbeats 600000 in

theorem hurwitz_hecke_square_selberg {p q : ℕ} [Fact p.Prime] [NeZero q]
    (k : ℕ) (n : ℤ) (qp : q<2*p) (ku : ¬p∣k) :
    estKloosterman (((p^2:ℕ):ZMod q)*(k:ZMod q)) (n:ZMod q) =
    ∑ d∈q.divisors, if d∣k ∧ (d:ℤ)∣n then
      (d:ℂ)*integerEstKloosterman (q/d) (p^2:ℕ) ((k/d:ℕ)*(n/d)) else 0 := by
  classical
  have pr := (Fact.out : p.Prime)
  by_cases eqp : q=p
  · subst q
    have unit : IsUnit (k:ZMod p) := (ZMod.isUnit_iff_coprime ..).mpr <| by
      exact ((Nat.Prime.coprime_iff_not_dvd pr).mpr ku).symm
    obtain ⟨u,hu⟩ := unit
    have move := est_move_unit u (0:ZMod p) (n:ZMod p)
    rw [hu] at move
    simp only [mul_zero] at move
    rw [pr.divisors,sum_insert (by simpa using pr.one_lt.ne),sum_singleton]
    have div1 : (1:ℕ)∣k ∧ ((1:ℕ):ℤ)∣n := ⟨one_dvd _,one_dvd _⟩
    have ndiv : ¬(p∣k ∧ (p:ℤ)∣n) := fun h=>ku h.1
    rw [ite_eq_left div1,ite_eq_right ndiv,add_zero,Nat.div_one,Nat.div_one]
    simp only [Nat.cast_one,Int.ediv_one,one_mul,integerEstKloosterman,
      dite_eq_right pr.ne_zero,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Nat.cast_pow,
      ZMod.natCast_self,zero_pow (by decide : 2≠0),zero_mul]
    exact move
  · have cp : p.Coprime q := pr.coprime_iff_not_dvd.mpr (by
      rintro ⟨m,eq⟩
      have nz : q≠0 := NeZero.ne q
      have pos := pr.pos
      by_cases m0:m=0
      · simp [m0] at eq
        exact nz eq
      by_cases m1:m=1
      · exact eqp (by simpa [m1] using eq)
      have ge : 2 ≤ m := by omega
      nlinarith [Nat.mul_le_mul_left p ge])
    exact est_shift_selberg (p^2) k n (cp.pow_left 2)

private theorem square_weighted {q : ℕ} [NeZero q] (p : ℕ) [Fact p.Prime] (hq : q<2*p)
    (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ) (units : ∀z∈S, ¬p∣z.1) :
    (∑ z ∈ S,w z*estKloosterman (((p^2:ℕ):ZMod q)*(z.1:ZMod q)) (z.2:ZMod q)) =
      ∑ d ∈ q.divisors,(d:ℂ)*∑ j ∈ (selbergPairs d S).image (reducedProduct d),
        selbergCoefficient d S w j*integerEstKloosterman (q/d) (p^2:ℕ) j := by
  classical
  rw [sum_congr rfl (fun z hz=>congrArg (w z * ·) (hurwitz_hecke_square_selberg z.1 z.2 hq (units z hz)))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  let A := selbergPairs d S
  let f := reducedProduct d
  let K := integerEstKloosterman (q/d) (p^2:ℕ)
  calc
    _ = (d:ℂ)*∑ z∈A,w z*K (f z) := by
      dsimp only [A,selbergPairs,f,reducedProduct,K]
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro z _
      split_ifs <;> ring
    _ = _ := by
      conv_rhs => rw [←mul_sum]
      congr 1
      have maps (z : ℕ × ℤ) (hz : z∈A) : f z ∈ A.image f := mem_image_of_mem _ hz
      rw [←sum_fiberwise_of_maps_to maps (fun z => w z*K (f z))]
      apply sum_congr rfl
      intro j _
      unfold selbergCoefficient
      rw [sum_mul]
      apply sum_congr rfl
      intro z hz
      rw [(mem_filter.mp hz).2]

private theorem square_divisor_reorder (C d : ℕ) (hd : 0<d) (F : ℕ → ℂ) :
    (∑ q ∈ (Icc 1 C).filter (fun q => d∣q),F q) = ∑ c∈Icc 1 (C/d),F (d*c) := by
  symm
  apply sum_bij (fun c _ => d*c)
  · intro c hc
    obtain ⟨lo,hi⟩ := mem_Icc.mp hc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd lo,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hi⟩,dvd_mul_right _ _⟩
  · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hd h
  · intro q hq
    obtain ⟨h,⟨c,rfl⟩⟩ := mem_filter.mp hq
    obtain ⟨lo,hi⟩ := mem_Icc.mp h
    exact ⟨c,mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun hc => by simp [hc] at lo),
      (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hi)⟩,rfl⟩
  · intro _ _; rfl

set_option maxHeartbeats 700000 in
private theorem square_moduli (C p : ℕ) [Fact p.Prime] (Cp : C < 2*p)
    (G : ℕ → ℂ) (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ) (units : ∀z∈S, ¬p∣z.1) :
    (∑ q∈Icc 1 C,G q*∑ z∈S,w z*integerEstKloosterman q (((p^2:ℕ):ℤ)*z.1) z.2) =
      ∑ d∈Icc 1 C,(d:ℂ)*∑ j∈(selbergPairs d S).image (reducedProduct d),
        selbergCoefficient d S w j*∑ c∈Icc 1 (C/d),G (d*c)*integerEstKloosterman c (p^2:ℕ) j := by
  classical
  let V := Icc 1 C
  let F (d q : ℕ) := (d:ℂ)*∑ j∈(selbergPairs d S).image (reducedProduct d),
    selbergCoefficient d S w j*integerEstKloosterman (q/d) (p^2:ℕ) j
  have per (q : ℕ) (hq : q∈V) :
      (∑ z∈S,w z*integerEstKloosterman q (((p^2:ℕ):ℤ)*z.1) z.2)=
        ∑ d∈V,if d∣q then F d q else 0 := by
    have qq : q≠0 := by have := (mem_Icc.mp hq).1; omega
    let : NeZero q := ⟨qq⟩
    have hdiv : q.divisors=V.filter (fun d => d∣q) := by
      ext d; constructor
      · intro hd
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero qq) (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hq).2⟩,Nat.dvd_of_mem_divisors hd⟩
      · intro hd; exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,qq⟩
    calc
      _ = ∑ z∈S,w z*estKloosterman (((p^2:ℕ):ZMod q)*(z.1:ZMod q)) (z.2:ZMod q) := by
        simp only [integerEstKloosterman,dite_eq_right qq,Int.cast_mul,Int.cast_natCast]
      _ = ∑ d∈q.divisors,F d q := square_weighted p ((mem_Icc.mp hq).2.trans_lt Cp) S w units
      _ = _ := by rw [hdiv,sum_filter]
  change (∑ q∈V,_) = ∑ d∈V,_
  rw [sum_congr rfl (fun q hq => congrArg (G q * ·) (per q hq))]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd' : 0<d := (mem_Icc.mp hd).1
  rw [←sum_filter,square_divisor_reorder C d hd']
  dsimp only [F]
  simp only [Nat.mul_div_cancel_left _ hd',mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro c _
  ring

set_option maxHeartbeats 800000 in
theorem hurwitz_hecke_square_windows (p C : ℕ) [Fact p.Prime] (H t : ℝ) (hh : 0<H) (hC : 2*H≤(C:ℝ)+1)
    (Cp : C<2*p) (S : Finset (ℕ × ℤ)) (w : ℕ × ℤ → ℂ) (units : ∀z∈S, ¬p∣z.1) :
    (∑ i∈range ⌈(5/2:ℝ)*H⌉₊,selbergModulusWindow H t (i+1)*
      ∑ z∈S,w z*integerEstKloosterman (i+1) (((p^2:ℕ):ℤ)*z.1) z.2) =
      ∑ d∈Icc 1 C,(d:ℂ)*∑ j∈(selbergPairs d S).image (reducedProduct d),
        selbergCoefficient d S w j*selbergModulusKernel (p^2) (H/d) t j := by
  have cut (c : ℕ) (hc : selbergModulusWindow H t c≠0) : c≤C := by
    have lt := (window_cutoff H t hh c hc).trans_le hC
    have : c<C+1 := by exact_mod_cast lt
    omega
  rw [←window_range H t hh C cut (fun q => ∑ z∈S,w z*integerEstKloosterman q (((p^2:ℕ):ℤ)*z.1) z.2),square_moduli C p Cp (selbergModulusWindow H t) S w units]
  apply sum_congr rfl;intro d hd;apply congrArg ((d:ℂ)* ·)
  apply sum_congr rfl;intro j _;apply congrArg (selbergCoefficient d S w j * ·)
  have posd := (mem_Icc.mp hd).1
  have pos : 0<(d:ℝ) := by exact_mod_cast posd
  have cutd (c : ℕ) (hc : selbergModulusWindow (H/d) t c≠0) : c≤C/d := by
    have e := cut (d*c) (by rwa [reducedWindow d H t posd c])
    exact (Nat.le_div_iff_mul_le posd).mpr (by simpa [mul_comm] using e)
  simp_rw [reducedWindow d H t posd]
  exact window_range (H/d) t (div_pos hh pos) (C/d) cutd _

end YoungWu
end

-- HeckeSquareSpectrum
section
open Complex Finset
namespace YoungWu


theorem hurwitz_hecke_square_spectrum {ε : ℝ} (he : 0<ε) :
    ∃ D:ℝ, 0<D ∧ ∀ (p:ℕ) [Fact p.Prime] (F J W t : ℝ)
      (S : Finset (ℕ×ℤ)) (w : ℕ×ℤ→ℂ), 0≤F → 0≤J → F*J≤p → 0≤W →
      (∀ z∈S, z.1<p) →
      (∀ z∈S, (z.1:ℝ)∈Set.Ioc F (2*F) ∧ (z.2.natAbs:ℝ)∈Set.Ioc J (2*J)) →
      (∀ z∈S, ‖w z‖≤W) →
    ‖∑ i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,selbergModulusWindow p t (i+1)*
        ∑ z∈S,w z*integerEstKloosterman (i+1) (((p^2:ℕ):ℤ)*z.1) z.2‖ ≤
      D*(1+|t|)^7*((p:ℝ)^2*(4*F*J)*p)^ε*(8*F*J)^ε*
        W*Real.sqrt (F*J)*(p:ℝ)*Real.sqrt p*(1+Real.log p) := by
  classical
  obtain ⟨D,Dp,blue⟩:=selberg_weighted_spectral he he
  refine ⟨24*D,by positivity,?_⟩
  intro p _ F J W t S w fp jp cap wp short box weights
  have pp := (Fact.out : p.Prime).pos
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  let C := 2*p-1
  have ec : C+1=2*p := by dsimp [C];omega
  have cm : 2*(p:ℝ)≤(C:ℝ)+1 := by exact_mod_cast ec.ge
  have unit (z) (hz:z∈S) : ¬p∣z.1 := by
    have pos : 0<z.1 := by exact_mod_cast (fp.trans_lt (box z hz).1.1)
    exact Nat.not_dvd_of_pos_of_lt pos (short z hz)
  rw [hurwitz_hecke_square_windows p C p t pr cm (by omega) S w unit]
  let Z := 4*F*J
  let V := D*(1+|t|)^7*((p:ℝ)^2*Z*p)^ε*(2*Z)^ε*W*Real.sqrt (F*J)
  have z0 : 0≤Z := by dsimp [Z];positivity
  have v0 : 0≤V := by dsimp [V];positivity
  have r : Real.sqrt (((p^2:ℕ):ℝ)) = p := by
    rw [Nat.cast_pow,Real.sqrt_sq pr.le]
  have sz : Real.sqrt (((p^2:ℕ):ℝ)*Z) ≤ 2*(p:ℝ)*Real.sqrt p := by
    rw [Real.sqrt_mul (by positivity),r]
    have rZ : Real.sqrt Z ≤ 2*Real.sqrt p := by
      have z : Z≤4*(p:ℝ) := by dsimp [Z];linarith
      calc
        _ ≤ Real.sqrt (4*(p:ℝ)) := Real.sqrt_le_sqrt z
        _ = 2*Real.sqrt p := by rw [Real.sqrt_mul (by norm_num)];norm_num
    nlinarith [mul_le_mul_of_nonneg_left rZ pr.le]
  let A := 3*V*(p:ℝ)*Real.sqrt p
  have a0 : 0≤A := by dsimp [A];positivity
  have band (d:ℕ) (dp:0<d) (dle:d≤p) (b:ℤ) (sb:b=1 ∨ b= -1)
      (j:ℝ) (jb:1/2≤j) (small:j*(d:ℝ)^2≤4*F*J) :
      (d:ℝ)*‖selbergSignedBand (p^2) d ((p:ℝ)/d) t S w b j‖ ≤
      A*(1/(d:ℝ)+1/(d:ℝ)^2) := by
    have dr : 0<(d:ℝ) := by exact_mod_cast dp
    have dh : 1≤(p:ℝ)/d := (one_le_div dr).mpr (by exact_mod_cast dle)
    have e:=blue (p^2) d p j Z F J W t b S w (by positivity) dp pr dh jb small fp jp wp sb box weights
    dsimp only at e
    unfold selbergSignedBand selbergModulusKernel selbergModulusWindow
    simp only [integerEstKloosterman,Nat.succ_ne_zero,dite_false,Int.cast_natCast,Int.cast_mul]
    apply e.trans
    rw [r,div_self pr.ne',Nat.cast_pow]
    change V*(Real.sqrt ((p:ℝ)^2*Z)+p*Real.sqrt p)*(1/(d:ℝ)+1/(d:ℝ)^2)≤_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have eqsz : Real.sqrt ((p:ℝ)^2*Z)≤2*(p:ℝ)*Real.sqrt p := by simpa only [Nat.cast_pow] using sz
    dsimp only [A]
    nlinarith only [mul_le_mul_of_nonneg_left eqsz v0]
  let layer := fun d=> selbergLayerSum (p^2) d p t S w
  change ‖∑ d∈Icc 1 C,layer d‖≤_
  have trim : (∑ d∈Icc 1 C,layer d)=∑ d∈Icc 1 p,layer d := by
    symm
    apply sum_subset (Icc_subset_Icc_right (by omega))
    intro d hd out
    have gt : p<d := by have := (mem_Icc.mp hd).1;by_contra! n;exact out (mem_Icc.mpr ⟨this,n⟩)
    have empty : selbergPairs d S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨zz,dz,_⟩:=mem_filter.mp hz
      have pos : 0<z.1 := by exact_mod_cast (fp.trans_lt (box z zz).1.1)
      exact (not_le_of_gt (lt_trans (short z zz) gt)) (Nat.le_of_dvd pos dz)
    simp [layer,selbergLayerSum,empty]
  rw [trim]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d∈Icc 1 p,4*(A*(1/(d:ℝ)+1/(d:ℝ)^2)) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨dp,dle⟩:=mem_Icc.mp hd
      exact selberg_small_layer (p^2) d p t F J S w dp fp jp box _ (by positivity) (band d dp dle)
    _ ≤ 4*A*((1+(1:ℝ))*(1+Real.log p)) := by
      simp_rw [←mul_assoc]
      rw [←mul_sum]
      rw [mul_assoc (4*A)]
      exact mul_le_mul_of_nonneg_left (reciprocal_sum p 1 (by norm_num)) (show 0≤4*A by positivity)
    _ = _ := by
      dsimp only [A,V,Z]
      rw [show 2*(4*F*J)=8*F*J by ring]
      ring

end YoungWu
end

-- HeckeSquareProfiles
section
open Complex Finset MeasureTheory
open scoped SchwartzMap FourierTransform
namespace YoungWu

theorem hurwitz_hecke_square_profiles {ε : ℝ} (he : 0<ε) :
    ∃ D : ℝ,0<D ∧ ∀ (p:ℕ) [Fact p.Prime] (F J V:ℝ)
      (S:Finset (ℕ×ℤ)) (f:ℕ×ℤ→𝓢(ℝ,ℂ)),
      0≤F → 0≤J → F*J≤p → 0≤V → (∀z∈S,z.1<p) →
      (∀z∈S,(z.1:ℝ)∈Set.Ioc F (2*F) ∧ (z.2.natAbs:ℝ)∈Set.Ioc J (2*J)) →
      (∀z∈S,HasCompactSupport (f z:ℝ→ℂ)) →
      (∀z∈S,(∫ u:ℝ,‖f z u‖)+((2*Real.pi)^9)⁻¹*(∫ u:ℝ,‖iteratedDeriv 9 (f z:ℝ→ℂ) u‖)≤V) →
      let u := fun i:ℕ=>((i+1:ℕ):ℝ)/p
      ‖∑ z∈S,∑ i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,
        ((dyadicWindow (u i):ℂ)*f z (u i))*
          integerEstKloosterman (i+1) (((p^2:ℕ):ℤ)*z.1) z.2‖ ≤
      D*((p:ℝ)^2*(4*F*J)*p)^ε*(8*F*J)^ε*V*Real.sqrt (F*J)*(p:ℝ)*Real.sqrt p*(1+Real.log p) := by
  classical
  obtain ⟨D,Dp,sp⟩:=hurwitz_hecke_square_spectrum he
  refine ⟨256*Real.pi*D,by positivity,?_⟩
  intro p _ F J V S f fp jp cap vp short box compact mass u
  let Q := range ⌈(5/2:ℝ)*(p:ℝ)⌉₊
  let k := fun (z:ℕ×ℤ) (i:ℕ)=>integerEstKloosterman (i+1) (((p^2:ℕ):ℤ)*z.1) z.2
  let v := fun z i=>(dyadicWindow (u i):ℂ)*k z i
  let A := D*((p:ℝ)^2*(4*F*J)*p)^ε*(8*F*J)^ε*Real.sqrt (F*J)*(p:ℝ)*Real.sqrt p*(1+Real.log p)
  have pp := (Fact.out : p.Prime).pos
  have A0 : 0≤A := by
    have lg:= Real.log_nonneg (by exact_mod_cast pp : 1≤(p:ℝ))
    dsimp [A];positivity
  have raw (t:ℝ) (γ : ℕ×ℤ→ℂ) (gg:∀z∈S,‖γ z‖≤1) :
      ‖∑ z∈S,γ z*∑ i∈Q,v z i*exp (2*(Real.pi:ℂ)*I*((t*u i:ℝ):ℂ))‖≤A*(1+|t|)^7 := by
    have b:=sp p F J 1 t S γ fp jp cap zero_le_one short box gg
    refine (le_of_eq (congrArg norm ?_)).trans (b.trans_eq ?_)
    · simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro z _
      dsimp only [u,v,k,selbergModulusWindow]
      ring
    · dsimp only [A];ring
  have env (z) (zs:z∈S) (t:ℝ) :
      (1+|t|)^7*‖(𝓕 (f z)) t‖ ≤ (256*V)*(1+t^2)⁻¹ :=
    (modulus_fourier_pointwise (f z) (compact z zs) t).trans <| by
      gcongr
      exact mass z zs
  have h:=modulus_family_transfer Q S u v f A0 (show 0≤256*V by positivity) raw env
  refine (le_of_eq (congrArg norm ?_)).trans (h.trans_eq ?_)
  · apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro i _
    dsimp only [v,k]
    ring
  · dsimp only [A];ring

end YoungWu
end

-- HeckeLocalWindow
section
open Real Set MeasureTheory
open scoped ContDiff
namespace YoungWu

private noncomputable def heckeLocalUnit : ContDiffBump (1:ℝ) :=
  ⟨1/8,1/4,by norm_num,by norm_num⟩

private theorem window_positive {x : ℝ} (lo : 1/2 < x) (hi : x < 2) :
    0 < dyadicWindow x := by
  unfold dyadicWindow
  by_cases h : x ≤ 1
  · rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-x)]
    exact sub_pos.mpr (smoothTransition.lt_one_of_lt_one (by linarith))
  · rw [smoothTransition.zero_of_nonpos (by linarith : 2-2*x ≤ 0),sub_zero]
    exact smoothTransition.pos_of_pos (by linarith)

noncomputable def hurwitzHeckeLocalWindow (x : ℝ) : ℝ :=
  heckeLocalUnit x / (dyadicWindow x + (1-heckeLocalUnit x))

theorem hurwitz_hecke_local_window_smooth : ContDiff ℝ ∞ hurwitzHeckeLocalWindow := by
  have wd : ContDiff ℝ ∞ dyadicWindow := by
    unfold dyadicWindow;exact (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x:ℝ=>2-x))).sub
      (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x:ℝ=>2-2*x)))
  apply heckeLocalUnit.contDiff.div (wd.add (contDiff_const.sub heckeLocalUnit.contDiff))
  intro x
  have pp : 0 ≤ dyadicWindow x := window_nonneg _
  have one : heckeLocalUnit x ≤ 1 := heckeLocalUnit.le_one
  by_cases h : heckeLocalUnit x = 0
  · linarith
  · have inb : x ∈ Function.support heckeLocalUnit := h
    rw [heckeLocalUnit.support_eq,Metric.mem_ball,Real.dist_eq] at inb
    have small : |x-1| < 1/4 := inb
    have q := abs_lt.mp small
    have pos := window_positive (by linarith : 1/2 <x) (by linarith : x<2)
    linarith

theorem hurwitz_hecke_local_window_eq {x : ℝ} (h : |x-1| ≤ 1/8) :
    dyadicWindow x * hurwitzHeckeLocalWindow x = 1 := by
  have one : heckeLocalUnit x = 1 :=
    heckeLocalUnit.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,heckeLocalUnit] using h)
  have q := abs_le.mp h
  have pos := window_positive (by linarith : 1/2 <x) (by linarith : x<2)
  simp [hurwitzHeckeLocalWindow,one,pos.ne']

noncomputable def hurwitzHeckeLocalModulus (x : ℝ) : ℝ := 1+(x-1)*heckeLocalUnit x

theorem hurwitz_hecke_local_modulus_smooth : ContDiff ℝ ∞ hurwitzHeckeLocalModulus := by
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul heckeLocalUnit.contDiff)

theorem hurwitz_hecke_local_modulus_pos (x : ℝ) : 0 < hurwitzHeckeLocalModulus x := by
  by_cases h : heckeLocalUnit x=0
  · simp [hurwitzHeckeLocalModulus,h]
  have inb : x ∈ Function.support heckeLocalUnit := h
  rw [heckeLocalUnit.support_eq, Metric.mem_ball,Real.dist_eq] at inb
  have hlt : |x-1| < 1/4 := inb
  have lo := (abs_lt.mp hlt).1
  have l : 0 ≤ heckeLocalUnit x := heckeLocalUnit.nonneg
  have e : heckeLocalUnit x ≤ 1 := heckeLocalUnit.le_one
  unfold hurwitzHeckeLocalModulus
  nlinarith [mul_nonneg (by linarith : 0 ≤ x-1+1/4) l]

theorem hurwitz_hecke_local_modulus_eq {x : ℝ} (h : |x-1| ≤ 1/8) :
    hurwitzHeckeLocalModulus x=x := by
  have one : heckeLocalUnit x=1 :=
    heckeLocalUnit.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,heckeLocalUnit] using h)
  simp [hurwitzHeckeLocalModulus,one]

end YoungWu
end
