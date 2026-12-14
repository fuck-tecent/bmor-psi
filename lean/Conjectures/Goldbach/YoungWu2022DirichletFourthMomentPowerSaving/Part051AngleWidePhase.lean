import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part048AspectLogDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part023HeckeParameterProfile

-- AngleWidePhase
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {N n m k c:ℕ} {b a:ℝ}

private theorem root_upper (np:0< N) (nu:n≤2*N):
    sqrt ((n:ℝ)+1)≤2*sqrt N:=by
  apply sqrt_le_iff.mpr
  rw [mul_pow,sq_sqrt (by positivity)]
  exact ⟨by positivity,by exact_mod_cast (show n+1≤2^2*N by omega)⟩

theorem sqrt_interval (np:0< N) (hi:n∈Ioc N (2*N)):
    sqrt N≤ sqrt n ∧ sqrt n≤2*sqrt N ∧
    2*sqrt N≤ sqrt ((n:ℝ)+1)+sqrt n ∧
    sqrt ((n:ℝ)+1)+sqrt n≤4*sqrt N:=by
  obtain ⟨l,r⟩:=mem_Ioc.mp hi
  have j:=root_upper np r
  have u:sqrt n≤ sqrt ((n:ℝ)+1):=sqrt_le_sqrt (by linarith)
  have e:sqrt N≤ sqrt n:=sqrt_le_sqrt (by exact_mod_cast l.le)
  exact ⟨e,u.trans j,by linarith,by linarith⟩

theorem increment (a:ℝ) (n:ℕ):
    -a*sqrt (n+1:ℕ)- -a*sqrt n= -a/(sqrt ((n:ℝ)+1)+sqrt n):=by
  push_cast
  rw [eq_div_iff (by positivity)]
  linear_combination -a*sq_sqrt (by positivity:0≤(n:ℝ)+1)+a*sq_sqrt (Nat.cast_nonneg n)

noncomputable def slope (s:ℝ) (m k c:ℕ):ℝ:=s*(sqrt m-sqrt k)/c
noncomputable def gap (N c m k:ℕ):ℝ:=((m:ℝ)-k)/(16*c*N)

theorem slope_size {s:ℝ} (np:0< N) (cp:0< c)
    (l:1≤ s) (r:s≤2) (mm:m∈Ioc N (2*N)) (km:k∈Ioc N (2*N)) (mk:k< m):
    0< gap N c m k ∧ 4*gap N c m k≤1 ∧
    4*sqrt N*gap N c m k≤ slope s m k c ∧ slope s m k c≤ sqrt N:=by
  have sp:0< sqrt N:=by positivity
  have a:0<(m:ℝ)-k:=sub_pos.mpr (by exact_mod_cast mk)
  have b:(m:ℝ)-k≤ N:=by
    rw [sub_le_iff_le_add]
    have u:=mem_Ioc.mp mm;have v:=mem_Ioc.mp km
    exact_mod_cast (show m≤ N+k by omega)
  obtain ⟨l1,r1,_⟩:=sqrt_interval np mm
  obtain ⟨l2,r2,_⟩:=sqrt_interval np km
  have sm:0< sqrt m:=sp.trans_le l1
  have u:0≤ s:=by linarith
  have cn:1≤(c:ℝ):=by exact_mod_cast cp
  have e:sqrt m-sqrt k=((m:ℝ)-k)/(sqrt m+sqrt k):=by
    rw [eq_div_iff (by positivity),mul_comm,←sq_sub_sq,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  unfold gap slope
  rw [e]
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [←mul_div_assoc,div_le_one (by positivity)]
    nlinarith
  · calc
      _ = 1*(((m:ℝ)-k)/(4*sqrt N))/c:=by
        field_simp
        rw [sq_sqrt (by positivity)]
        norm_num
      _ ≤ _:=by gcongr;linarith
  · calc
      _ ≤ 2*((N:ℝ)/(2*sqrt N))/1:=by gcongr;linarith
      _ = _:=by field_simp;rw [sq_sqrt (by positivity)]

theorem negative_slope (np:0< N) {d:ℝ} (dp:0< d) (ds:4*d≤1)
    (al:4*sqrt N*d≤ a) (au:a≤ sqrt N):
    ‖∑ n ∈ Ioc N (2*N), eK (-a*sqrt n)‖ ≤ 1/d:=by
  have ap:0≤ a:=(by positivity:0≤4*sqrt N*d).trans al
  have diff (n:ℕ) (h:N< n) (u:n≤2*N):
      -1+d≤ -a*sqrt (n+1:ℕ)- -a*sqrt n ∧
      -a*sqrt (n+1:ℕ)- -a*sqrt n≤ -d:=by
    obtain ⟨_,_,l,r⟩:=sqrt_interval np (mem_Ioc.mpr ⟨h,u⟩)
    rw [increment,neg_div]
    have yl:d≤ a/(sqrt ((n:ℝ)+1)+sqrt n):=by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right r dp.le).trans al
    have yu:a/(sqrt ((n:ℝ)+1)+sqrt n)≤1/2:=by
      rw [div_le_iff₀ (by positivity)]
      linarith
    constructor <;> linarith
  apply kusmin_landau (m:= -1) dp (by linarith)
  · intro n h u
    simpa only [Int.cast_neg,Int.cast_one] using (diff n h u).1
  · intro n h u
    simpa only [Int.cast_neg,Int.cast_one,neg_add_cancel,zero_sub] using (diff n h u).2
  · intro n _ _
    change -a*sqrt (n+1:ℕ)- -a*sqrt n≤ -a*sqrt (n+1+1:ℕ)- -a*sqrt (n+1:ℕ)
    rw [increment,increment,neg_div,neg_div,neg_le_neg_iff]
    push_cast
    gcongr <;> linarith

theorem slope_sum {s:ℝ} (np:0< N) (cp:0< c)
    (l:1≤|s|) (r:|s|≤2) (mm:m∈Ioc N (2*N)) (km:k∈Ioc N (2*N)) (mk:k< m):
    ‖∑ n∈Ioc N (2*N),eK (slope s m k c*sqrt n)‖≤16*c*N*((↑(m-k):ℝ)⁻¹):=by
  obtain ⟨dp,ds,al,au⟩:=slope_size np cp l r mm km mk
  have z:=negative_slope np dp ds al au
  rw [gap,div_div_eq_mul_div,one_mul,div_eq_mul_inv,←Nat.cast_sub mk.le] at z
  rcases le_total s 0 with hs|hs
  · rw [abs_of_nonpos hs] at z
    simpa only [slope,neg_mul,neg_div,neg_neg] using z
  rw [abs_of_nonneg hs] at z
  simp only [neg_mul,eK_neg,←map_sum,RCLike.norm_conj] at z
  exact z

end Sieve
end YoungWu.Angle
end

-- AngleWideRow
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {N m k c : ℕ} {s:ℝ}

noncomputable def tone (s:ℝ) (c m n:ℕ):ℂ:= eK (s*sqrt m*sqrt n/c)

noncomputable def prodNorm (s:ℝ) (N c m k:ℕ):ℝ:=
  ‖∑ n∈Ioc N (2*N),tone s c m n * conj (tone s c k n)‖

theorem prod_swap (s:ℝ) (N c m k:ℕ):prodNorm s N c m k = prodNorm s N c k m:=by
  unfold prodNorm
  rw [←RCLike.norm_conj (∑ n∈Ioc N (2*N),tone s c m n * conj (tone s c k n))]
  simp only [map_sum,map_mul,starRingEnd_self_apply,mul_comm]

theorem prod_bound (np:0< N) (cp:0< c) (l:1≤|s|) (r:|s|≤2)
    (mm:m∈Ioc N (2*N)) (km:k∈Ioc N (2*N)) (mk:k< m):
    prodNorm s N c m k≤16*c*N*((↑(m-k):ℝ)⁻¹):=by
  have eq (n:ℕ): tone s c m n * conj (tone s c k n)=eK (slope s m k c*sqrt n):=by
    rw [tone,tone,←eK_sub,slope]
    congr 1
    ring
  simp only [prodNorm,eq]
  exact slope_sum np cp l r mm km mk

theorem harmonic_row (_np:0< N) (f:ℕ→ℕ) (small:∀k∈Ioc N (2*N),f k≤ N)
    (inj:∀k∈Ioc N (2*N),∀j∈Ioc N (2*N),0< f k→f k=f j→k=j):
    (∑ k∈Ioc N (2*N),((f k:ℝ)⁻¹))≤ 1+Real.log N:=by
  let S := (Ioc N (2*N)).filter (fun k=>0< f k)
  have harm:=harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at harm
  refine le_trans ?_ harm
  have eq : (∑ k∈Ioc N (2*N), ((f k:ℝ)⁻¹))=(∑k∈S,((f k:ℝ)⁻¹)):=by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro k hk hn
    have : f k=0:=Nat.eq_zero_of_not_pos (fun h=>hn (mem_filter.mpr ⟨hk,h⟩))
    simp [this]
  rw [eq]
  refine sum_le_sum_of_injOn f ?_ ?_ (fun _ _=>le_rfl) (fun _ _ _=>by positivity)
  · intro k hk j hj
    exact inj k (mem_filter.mp hk).1 j (mem_filter.mp hj).1 (mem_filter.mp hk).2
  · intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    obtain ⟨u,v⟩:=mem_filter.mp hk
    exact mem_Icc.mpr ⟨v,small k u⟩

theorem prod_row (np:0< N) (cp:0< c) (l:1≤|s|) (r:|s|≤2) (mm:m∈Ioc N (2*N)):
    (∑ k∈Ioc N (2*N),prodNorm s N c m k)≤64*c*N*(1+Real.log N):=by
  have mu:=mem_Ioc.mp mm
  have a:=harmonic_row np (fun k=> m-k)
    (by intro k hk;have:=mem_Ioc.mp hk;omega) (by intros;omega)
  have b:=harmonic_row np (fun k=> k-m)
    (by intro k hk;have:=mem_Ioc.mp hk;omega) (by intros;omega)
  calc
    _ ≤ ∑ k∈Ioc N (2*N),((if m=k then (N:ℝ) else 0) +
      16*c*N*((↑(m-k):ℝ)⁻¹ + (↑(k-m):ℝ)⁻¹)):=by
        refine sum_le_sum fun k km=>?_
        rcases lt_trichotomy k m with mk|eq|mk
        · exact (prod_bound np cp l r mm km mk).trans (by
            apply le_add_of_nonneg_of_le (by split <;> positivity)
            gcongr;exact le_add_of_nonneg_right (by positivity))
        · subst k
          rw [ite_eq_left rfl]
          refine le_add_of_le_of_nonneg ?_ (by positivity)
          refine (norm_sum_le _ _).trans ?_
          simp [tone,Nat.card_Ioc,show 2*N-N=N by omega]
        · rw [prod_swap]
          exact (prod_bound np cp l r km mm mk).trans (by
            apply le_add_of_nonneg_of_le (by split <;> positivity)
            gcongr;exact le_add_of_nonneg_left (by positivity))
    _ ≤ (N:ℝ)+16*c*N*((1+Real.log N)+(1+Real.log N)):=by
      rw [sum_add_distrib,←mul_sum,sum_add_distrib,sum_ite_eq,ite_eq_left mm]
      gcongr
    _ ≤ _:=by
      have u:1≤(c:ℝ):=by exact_mod_cast cp
      have v:=Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast np)
      nlinarith [mul_nonneg (show 0≤(c:ℝ)*N by positivity) v]

end Sieve
end YoungWu.Angle
end

-- AngleWideMatrix
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

noncomputable def Ltwo (N:ℕ) (x:ℕ→ℂ):ℝ:=∑m∈Ioc N (2*N), ‖x m‖^2
noncomputable def stretch (c N:ℕ):ℝ:=(c:ℝ)*N*(1+log N)
noncomputable def out (N c:ℕ) (s:ℝ) (x:ℕ→ℂ) (n:ℕ):ℂ :=
  ∑m∈Ioc N (2*N),x m*tone s c m n
theorem Ltwo_nonneg (N:ℕ) (x:ℕ→ℂ):0≤ Ltwo N x:=by unfold Ltwo; positivity
theorem stretch_nonneg (c N:ℕ):0≤ stretch c N:=by
  rcases N.eq_zero_or_pos with e|p
  · simp [stretch,e]
  have := log_nonneg (by exact_mod_cast p:1≤(N:ℝ))
  unfold stretch
  positivity

theorem matrix_bound {I:Finset ℕ} {D:ℕ→ℕ→ℝ} {R:ℝ} (z:ℕ→ℝ)
    (pos:∀m k,0≤ D m k) (symm:∀m k,D m k=D k m)
    (row:∀m∈I,(∑ k∈I,D m k)≤ R):
    (∑ m∈I,∑ k∈I,z m*z k*D m k)≤ R*∑m∈I,z m^2:=by
  have w:(∑m∈I,∑k∈I,z m^2*D m k)≤ R*∑m∈I,z m^2:=by
    rw [mul_sum]
    refine sum_le_sum fun m h=>?_
    rw [←mul_sum,mul_comm]
    gcongr
    exact row m h
  have sw:(∑m∈I,∑k∈I,z k^2*D m k)≤ R*∑m∈I,z m^2:=by
    rw [sum_comm]
    exact le_trans (sum_le_sum fun i _=> sum_le_sum fun j _=> le_of_eq (by rw [symm j i])) w
  have q:(∑m∈I,∑k∈I,z m*z k*D m k)≤
      ∑m∈I,∑k∈I,(z m^2*D m k+z k^2*D m k)/2:=by
    refine sum_le_sum fun m _=> sum_le_sum fun k _=>?_
    nlinarith [mul_nonneg (sq_nonneg (z m-z k)) (pos m k)]
  simp only [←sum_div,sum_add_distrib] at q
  linarith

variable {N c:ℕ} {s:ℝ}
theorem out_bound (np:0< N) (cp:0< c) (l:1≤|s|) (r:|s|≤2) (x:ℕ→ℂ):
    Ltwo N (out N c s x)≤64*stretch c N*Ltwo N x:=by
  let I:=Ioc N (2*N)
  have eq: Ltwo N (out N c s x)=
      (∑m∈I,∑k∈I,x m*conj (x k)*(∑n∈I,tone s c m n*conj (tone s c k n))).re:=by
    simp only [mul_sum]
    conv_rhs => arg 1;arg 2;ext;rw [sum_comm]
    rw [sum_comm]
    unfold Ltwo
    rw [Complex.re_sum]
    refine sum_congr rfl fun n _=>?_
    rw [←Complex.normSq_eq_norm_sq,←Complex.ofReal_re (Complex.normSq _),←Complex.mul_conj]
    unfold out
    rw [map_sum,sum_mul]
    congr 1
    refine sum_congr rfl fun m _=>?_
    rw [mul_sum]
    refine sum_congr rfl fun k _=>?_
    rw [map_mul]
    ring
  rw [eq,stretch,←mul_assoc,←mul_assoc]
  apply le_trans (Complex.re_le_norm _)
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun m _=> norm_sum_le _ _)).trans ?_
  simp only [norm_mul,RCLike.norm_conj]
  exact matrix_bound (D:=prodNorm s N c) (fun k=> ‖x k‖) (fun _ _=> norm_nonneg _)
    (prod_swap s N c) (fun _ hm=> prod_row np cp l r hm)

theorem tone_bound (np:0< N) (cp:0< c) (l:1≤|s|) (r:|s|≤2) (x y:ℕ→ℂ):
    ‖∑ m∈Ioc N (2*N),∑ n∈Ioc N (2*N), x m*y n*tone s c m n‖≤
      8*sqrt (stretch c N)*sqrt (Ltwo N x)*sqrt (Ltwo N y):=by
  rw [sum_comm]
  have eq (n:ℕ) : (∑m∈Ioc N (2*N), x m*y n*tone s c m n) = out N c s x n * y n:=by
    rw [out,sum_mul]
    exact sum_congr rfl fun m _=> by ring
  simp only [eq]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt ..).trans ?_
  change sqrt (Ltwo N (out N c s x))*sqrt (Ltwo N y)≤_
  refine (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (out_bound np cp l r x)) (sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_mul (by have:=stretch_nonneg c N;positivity),sqrt_mul (by norm_num)]
  rw [show sqrt 64=8 by norm_num]

end Sieve
end YoungWu.Angle
end

-- AngleWideResidue
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {N c:ℕ} {s:ℝ}

noncomputable def twists (N c:ℕ) (s:ℝ) (x y:ℕ→ℂ):ℂ:=
  ∑m∈Ioc N (2*N),∑n∈Ioc N (2*N),kl c m n*(x m*y n*tone s c m n)

noncomputable def vary {c:ℕ} [NeZero c] (u:(ZMod c)ˣ) (x:ℕ→ℂ) (m:ℕ):ℂ:=
  ZMod.stdAddChar ((m:ZMod c)*(u:ZMod c))*x m

theorem twists_open (N c:ℕ) [NeZero c] (s:ℝ) (x y:ℕ→ℂ):
    twists N c s x y=∑u:(ZMod c)ˣ,∑m∈Ioc N (2*N),∑n∈Ioc N (2*N),
      vary u x m*vary u⁻¹ y n*tone s c m n:=by
  unfold twists
  have cn:=NeZero.ne c
  simp only [kl,dite_eq_right cn,Erdos287.MaassPoincare.kloostermanSum,
    AddChar.map_add_eq_mul,Int.cast_natCast,vary,sum_mul]
  conv_lhs => arg 2;ext;rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun u _=> sum_congr rfl fun m _=> sum_congr rfl fun n _=> by ring

theorem vary_mass (N:ℕ) {c:ℕ} [NeZero c] (u:(ZMod c)ˣ) (x:ℕ→ℂ):
    Ltwo N (vary u x)=Ltwo N x:=by
  have one (v:ZMod c):‖ZMod.stdAddChar v‖=1:=Circle.norm_coe _
  simp only [Ltwo,vary,norm_mul,one,one_mul]

theorem twists_bound (np:0< N) (cp:0< c) (l:1≤|s|) (r:|s|≤2) (x y:ℕ→ℂ):
    ‖twists N c s x y‖≤(c:ℝ)*(8*sqrt (stretch c N)*sqrt (Ltwo N x)*sqrt (Ltwo N y)):=by
  letI : NeZero c:=⟨cp.ne'⟩
  rw [twists_open]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun u _=> tone_bound np cp l r (vary u x) (vary u⁻¹ y))).trans ?_
  simp only [vary_mass,sum_const,card_univ,nsmul_eq_mul]
  have uc:Fintype.card (ZMod c)ˣ≤ c:=(Fintype.card_le_of_injective
    (fun u:(ZMod c)ˣ=>(u:ZMod c)) (fun _ _ e=> Units.ext e)).trans_eq (ZMod.card c)
  gcongr

noncomputable def tilt (x:ℕ→ℂ) (d m:ℕ) :ℂ:=(sqrt m:ℂ)^d*x m

theorem tilt_mass (N d:ℕ) (x:ℕ→ℂ):
    sqrt (Ltwo N (tilt x d))≤ sqrt (2*N:ℝ)^d*sqrt (Ltwo N x):=by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (Ltwo_nonneg ..),Ltwo,Ltwo,mul_sum]
  refine sum_le_sum fun m h=>?_
  rw [tilt,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow]
  have := (mem_Ioc.mp h).2
  gcongr
  exact_mod_cast this

theorem conj_mass (N:ℕ) (x:ℕ→ℂ): Ltwo N (fun m=> conj (x m))=Ltwo N x:=by
  simp only [Ltwo,RCLike.norm_conj]

end Sieve
end YoungWu.Angle
end

-- AngleWideFlux
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {N c:ℕ} {s:ℝ}

noncomputable def chord (c m n:ℕ) (x:ℕ→ℂ) :ℂ:=
  x m*conj (x n)*(kl c m n * ((2*π/(c:ℝ):ℝ):ℂ))

noncomputable def jet (d:ℕ) (X t:ℝ):ℂ:=
  ((X:ℂ)*Complex.I)^d * Complex.exp (((X*t:ℝ):ℂ)*Complex.I)

noncomputable def flux (N c:ℕ) (x:ℕ→ℂ) (d:ℕ) (s:ℝ):ℂ:=
  ∑m∈Ioc N (2*N),∑n∈Ioc N (2*N),chord c m n x * jet d (ray m n c) s

theorem jet_deriv (d:ℕ) (X t:ℝ):HasDerivAt (jet d X) (jet (d+1) X t) t:=by
  have a:=(((Complex.ofRealCLM.hasDerivAt.const_mul (X:ℂ)).mul_const Complex.I).cexp
      (x:=t))
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] at a
  have b:=a.const_mul (((X:ℂ)*Complex.I)^d)
  simp only [jet,Complex.ofReal_mul,pow_succ]
  convert b using 1
  · funext y; simp only [jet,Complex.ofReal_mul]
  · ring

theorem flux_deriv (N c:ℕ) (x:ℕ→ℂ) (d:ℕ) (s:ℝ):
    HasDerivAt (flux N c x d) (flux N c x (d+1) s) s:=by
  unfold flux
  refine HasDerivAt.fun_sum fun m _=> HasDerivAt.fun_sum fun n _=>?_
  exact (jet_deriv d (ray m n c) s).const_mul _

theorem jet_factor (m n c d:ℕ) (s:ℝ):
    jet d (ray m n c) s= ((↑(4*π/(c:ℝ):ℝ):ℂ)*Complex.I)^d *
      ((sqrt m:ℂ)^d * (sqrt n:ℂ)^d) * tone (2*s) c m n:=by
  simp only [jet,ray,sqrt_mul (Nat.cast_nonneg m),tone,eK,←mul_pow]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 3
    ring

theorem flux_twists (N c d:ℕ) (s:ℝ) (x:ℕ→ℂ):
    flux N c x d s=((2*π/c:ℝ):ℂ)*((↑(4*π/(c:ℝ):ℝ):ℂ)*Complex.I)^d*
      twists N c (2*s) (tilt x d) (tilt (fun n=> conj (x n)) d):=by
  simp only [flux,twists,chord,jet_factor,tilt,mul_sum]
  exact sum_congr rfl fun m _=> sum_congr rfl fun n _=> by ring

theorem flux_bound (np:0< N) (cp:0< c) (l:1/2≤|s|) (r:|s|≤1) (x:ℕ→ℂ) (d:ℕ):
    ‖flux N c x d s‖≤16*π*(8*π*N/c)^d*sqrt (stretch c N)*Ltwo N x:=by
  have u:1≤|2*s|:=by rw [abs_mul,abs_of_pos (by norm_num: (0:ℝ)<2)];linarith
  have v:|2*s|≤2:=by rw [abs_mul,abs_of_pos (by norm_num: (0:ℝ)<2)];linarith
  rw [flux_twists,norm_mul,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (twists_bound np cp u v _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (tilt_mass N d x) (by positivity))
    (tilt_mass N d (fun n=> conj (x n))) (by positivity) (by positivity)) (by positivity))
    (by positivity)).trans_eq ?_
  rw [conj_mass]
  have e : 8*π*N/(c:ℝ) = 4*π/c*(sqrt (2*N:ℝ)*sqrt (2*N:ℝ)):=by
    rw [mul_self_sqrt (by positivity)]
    ring
  rw [e,mul_pow,mul_pow]
  have h:2*π/(c:ℝ)*c=2*π:=div_mul_cancel₀ _ (by positivity)
  linear_combination (4*π/(c:ℝ))^d * 8 * sqrt (stretch c N) *
    (sqrt (2*N:ℝ)^d)^2 * (sqrt (Ltwo N x))^2 * h +
    16*π*(4*π/(c:ℝ))^d*sqrt (stretch c N)*(sqrt (2*N:ℝ)^d)^2 *
      sq_sqrt (Ltwo_nonneg N x)

end Sieve
end YoungWu.Angle
end

-- AngleWideUniform
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {N c m n:ℕ}

theorem ray_upper (hm:m∈Ioc N (2*N)) (hn:n∈Ioc N (2*N)):
    ray m n c≤8*π*N/c:=by
  have e:sqrt ((m:ℝ)*n)≤2*N:=by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2
  rw [ray,show (8:ℝ)*π*N=4*π*(2*N) by ring]
  gcongr

theorem flux_crude (cp:0< c) (N:ℕ) (x:ℕ→ℂ) (d:ℕ) (s:ℝ):
    ‖flux N c x d s‖≤2*π*(8*π*N/c)^d*N*Ltwo N x:=by
  let T:=Ioc N (2*N)
  have card:T.card=N:=by simp [T,Nat.card_Ioc];omega
  have b:(∑m∈T,‖x m‖)^2≤(N:ℝ)*Ltwo N x:=by
    simpa only [card,Ltwo] using sq_sum_le_card_mul_sum_sq (s:=T) (f:=fun m=>‖x m‖)
  calc
    _ ≤ 2*π*(8*π*N/c)^d*(∑m∈T,‖x m‖)^2:=by
      rw [sq,mul_assoc]
      simp only [sum_mul,mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm=>(norm_sum_le _ _).trans
        (sum_le_sum fun n hn=>?_))
      simp only [chord,jet,norm_mul,RCLike.norm_conj,norm_pow,Complex.norm_I,
        Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (show (0:ℝ)≤2*π/c by positivity),
        abs_of_nonneg (show 0≤ ray m n c by unfold ray;positivity)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (kl_le c m n) (by positivity)) (by positivity))
        (pow_le_pow_left₀ (by unfold ray;positivity) (ray_upper hm hn) _) (by unfold ray;positivity)
        (by positivity)).trans_eq ?_
      field_simp
    _ ≤ _:= by rw [mul_assoc _ (N:ℝ)]; gcongr

noncomputable def fee (N c:ℕ) (x:ℕ→ℂ):ℝ :=
  16*π*(8*π*N/c)^2*sqrt (stretch c N)*Ltwo N x

theorem fee_pos (N c:ℕ) (x:ℕ→ℂ):0≤ fee N c x:=by
  have:=Ltwo_nonneg N x
  unfold fee
  positivity

theorem ratio_large (cp:0< c) (cn:c≤ N): 1≤8*π*N/c:=by
  have j:1≤8*π:=by linarith [Real.pi_gt_three]
  rw [one_le_div (by positivity)]
  exact (show (c:ℝ)≤ N by exact_mod_cast cn).trans
    (le_mul_of_one_le_left (by positivity) j)

theorem stretch_floor (np:0< N) (c:ℕ): (c:ℝ)*N≤ stretch c N:=by
  have u:=log_nonneg (by exact_mod_cast np :1≤(N:ℝ))
  exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem fee_crude (cp:0< c) (cn:c≤ N) (x:ℕ→ℂ) (t:ℝ):
    ‖flux N c x 0 t‖≤ fee N c x:=by
  have np:=cp.trans_le cn
  have cnt:(c:ℝ)≤ N:=by exact_mod_cast cn
  have b:(c:ℝ)≤ sqrt (stretch c N):=by
    refine le_sqrt_of_sq_le ?_
    exact le_trans (by rw [sq];gcongr) (stretch_floor np c)
  have a:(N:ℝ)≤(8*π*N/c)^2*sqrt (stretch c N):=by
    calc
      _ ≤ 8*π*N/c*c:=by
        rw [div_mul_cancel₀ _ (by positivity)]
        exact le_mul_of_one_le_left (by positivity) (by linarith [pi_gt_three])
      _ ≤ _:=mul_le_mul (le_self_pow₀ (ratio_large cp cn) (by decide)) b (by positivity) (by positivity)
  refine (flux_crude cp N x 0 t).trans ?_
  rw [pow_zero,mul_one,fee,mul_assoc (16*π)]
  have :=Ltwo_nonneg N x
  gcongr;norm_num

theorem fee_small (np:0< N) (nc:N≤ c) (x:ℕ→ℂ) (t:ℝ):
    ‖flux N c x 2 t‖≤ fee N c x:=by
  have b:(N:ℝ)≤ sqrt (stretch c N):=by
    refine le_sqrt_of_sq_le ?_
    exact le_trans (by rw [sq];gcongr) (stretch_floor np c)
  refine (flux_crude (np.trans_le nc) N x 2 t).trans ?_
  have :=Ltwo_nonneg N x
  unfold fee
  gcongr;norm_num

end Sieve
end YoungWu.Angle
end

-- AngleWideHermite
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {f g h:ℝ→ℂ} {a s M:ℝ}

noncomputable def lineAt (f g:ℝ→ℂ) (a:ℝ) (z:ℂ):ℂ :=
  f a+(z-a)*g a

theorem line_error (df:∀t,HasDerivAt f (g t) t)
    (dg:∀t,HasDerivAt g (h t) t) (mp:0≤ M)
    (hi:∀t∈Set.uIcc a s,‖h t‖≤ M):
    ‖f s-lineAt f g a s‖≤ M*(s-a)^2:=by
  have b:∀t∈Set.uIcc a s,‖g t-g a‖≤ M*|s-a|:=by
    intro t ht
    have b:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _=>(dg x).hasDerivWithinAt) hi (convex_uIcc a s) Set.left_mem_uIcc ht
    apply b.trans
    rw [Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ mp
    have hb:=Real.dist_left_le_of_mem_uIcc ht
    rw [dist_comm a t,dist_comm a s,Real.dist_eq,Real.dist_eq] at hb
    exact hb
  let R:ℝ→ℂ:=fun x=> f x-lineAt f g a x
  have d (t:ℝ):HasDerivAt R (g t-g a) t:=by
    apply (df t).sub
    have q:=(((Complex.ofRealCLM.hasDerivAt (x:=t)).sub_const (a:ℂ)).mul_const (g a)).const_add (f a)
    simpa only [lineAt,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using q
  have q:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _=>(d x).hasDerivWithinAt) b (convex_uIcc a s) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show R a=0 by simp [R,lineAt],sub_zero,Real.norm_eq_abs,mul_assoc,←sq,sq_abs] at q
  exact q

theorem line_global (df:∀t,HasDerivAt f (g t) t)
    (dg:∀t,HasDerivAt g (h t) t) (mp:0≤ M)
    (bf:∀t,|t|≤1→ ‖f t‖≤ M) (bg:∀a,|a|=1→ ‖g a‖≤ M)
    (bh:∀t,1/2≤|t|→|t|≤1→ ‖h t‖≤ M) (ha:|a|=1) (hs:|s|≤1):
    ‖f s-lineAt f g a s‖≤16*M*(s-a)^2:=by
  rcases le_total |s-a| (1/2) with u|u
  · refine (line_error df dg mp ?_).trans (by gcongr;linarith)
    intro t ht
    have hb:=Real.dist_left_le_of_mem_uIcc ht
    rw [Real.dist_eq,Real.dist_eq,abs_sub_comm a s] at hb
    have ht' := Set.uIcc_subset_Icc (abs_le.mp ha.le) (abs_le.mp hs) ht
    refine bh t ?_ (abs_le.mpr ht')
    linarith [abs_sub_abs_le_abs_sub a t]
  · have st:|s-a|≤2:=by linarith [abs_sub s a]
    have e:‖lineAt f g a s‖≤ M+2*M:=by
      refine (norm_add_le ..).trans (add_le_add (bf a ha.le) ?_)
      rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul st (bg a ha) (norm_nonneg _) (by norm_num)
    refine (norm_sub_le ..).trans ((add_le_add (bf s hs) e).trans ?_)
    have y:1/4≤(s-a)^2:=by rw [←sq_abs];nlinarith
    nlinarith

end Sieve
end YoungWu.Angle
end

-- AngleWideBlend
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

noncomputable def cubic (s:ℝ):ℝ:=(1+s)^2*(2-s)/4
noncomputable def approx4 (f g:ℝ→ℂ) (s:ℝ):ℂ:=
  (cubic s:ℂ)*lineAt f g 1 s+(cubic (-s):ℂ)*lineAt f g (-1) s

theorem approx4_poly (f g:ℝ→ℂ):
    ∃ b:ℕ→ℂ,∀s:ℝ, approx4 f g s = ∑j∈range 5,b j*(s:ℂ)^j:=by
  let A:=f 1-g 1
  let B:=g 1
  let C:=f (-1)+g (-1)
  let D:=g (-1)
  refine ⟨fun j=> if j=0 then (A+C)/2 else if j=1 then (B+D)/2+3*(A-C)/4
    else if j=2 then 3*(B-D)/4 else if j=3 then (C-A)/4 else (D-B)/4,?_⟩
  intro s
  norm_num [sum_range_succ,approx4,cubic,lineAt,A,B,C,D]
  ring

variable {f g h:ℝ→ℂ} {s M:ℝ}

theorem cubic_err {u:ℂ} (_mp:0≤ M) (hs:|s|≤1) (hu:‖u‖≤16*M*(s-1)^2):
    ‖(cubic s:ℂ)*u‖≤12*M*(1-s^2)^2:=by
  obtain ⟨l,r⟩:=abs_le.mp hs
  have t:0≤2-s:=by linarith
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,cubic,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((1+s)^2*3/4)*(16*M*(s-1)^2):=by
      apply mul_le_mul _ hu (by positivity) (by positivity)
      gcongr;linarith
    _ = _:=by ring

theorem approx4_line (mp:0≤M) (est:∀a:ℝ,|a|=1→
    ‖f s-lineAt f g a s‖≤16*M*(s-a)^2) (hs:|s|≤1):
    ‖f s-approx4 f g s‖≤24*M*(1-s^2)^2:=by
  have e: f s-approx4 f g s =
      (cubic s:ℂ)*(f s-lineAt f g 1 s)+(cubic (-s):ℂ)*(f s-lineAt f g (-1) s):=by
    unfold approx4 cubic
    push_cast
    ring
  rw [e]
  have p:=est 1 (by simp)
  have n:=est (-1) (by simp)
  rw [show (s- -1)^2=(-s-1)^2 by ring] at n
  refine (norm_add_le ..).trans ((add_le_add (cubic_err mp hs p)
    (cubic_err mp (by rwa [abs_neg]) n)).trans_eq ?_)
  ring

end Sieve
end YoungWu.Angle
end

-- AngleWideDrop
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {N c K D:ℕ}

theorem fee_d (np:0< N) (cp:0< c) (cn:c≤ N) (x:ℕ→ℂ) {t:ℝ} (l:1/2≤|t|) (r:|t|≤1)
    {d:ℕ} (hd:d≤2): ‖flux N c x d t‖≤ fee N c x:=by
  refine (flux_bound np cp l r x d).trans ?_
  have z:=Ltwo_nonneg N x
  unfold fee
  gcongr
  exact ratio_large cp cn

theorem flux_approx (np:0< N) (cp:0< c) (x:ℕ→ℂ):
    ∃ b:ℕ→ℂ,∀t:ℝ, |t|≤1→
      ‖flux N c x 0 t-∑j∈range 5,b j*(t:ℂ)^j‖≤24*fee N c x*(1-t^2)^2:=by
  obtain ⟨b,be⟩:=approx4_poly (flux N c x 0) (flux N c x 1)
  refine ⟨b,fun t ht=>?_⟩
  rw [←be]
  have p:=fee_pos N c x
  apply approx4_line p _ ht
  intro a ha
  rcases le_total c N with cn|nc
  · exact line_global (flux_deriv N c x 0) (flux_deriv N c x 1) p
      (fun y _=> fee_crude cp cn x y)
      (fun y hy=> fee_d np cp cn x (by linarith) hy.le (by decide))
      (fun y yl yr=> fee_d np cp cn x yl yr le_rfl) ha ht
  · exact (line_error (flux_deriv N c x 0) (flux_deriv N c x 1) p
      (fun y _=> fee_small np nc x y)).trans (by gcongr;linarith)

theorem flux_cont (N c:ℕ) (x:ℕ→ℂ) (d:ℕ):Continuous (flux N c x d):=
  continuous_iff_continuousAt.mpr fun s=>(flux_deriv N c x d s).continuousAt

noncomputable def ringArc (K D N c:ℕ) (x:ℕ→ℂ) : ℂ:=
  ∑m∈Ioc N (2*N),∑n∈Ioc N (2*N),x m*conj (x n)*arc K D 2 m n c

theorem ringArc_flux (K D N c:ℕ) (x:ℕ→ℂ):
    ringArc K D N c x=(2*(π:ℂ))⁻¹ * ∫ t in -π..π,
      pulse K D 6 t * flux N c x 0 (sin t):=by
  let w:ℕ→ℕ→ℝ→ℂ:=fun m n t=> pulse K D 6 t*(chord c m n x * osc (ray m n c) t)
  have a (m n:ℕ):Continuous (w m n):=(pulse_cont ..).mul
    (continuous_const.mul (osc_cont ..))
  have e (t:ℝ):pulse K D 6 t*flux N c x 0 (sin t)=
      ∑m∈Ioc N (2*N),∑n∈Ioc N (2*N),w m n t:=by
    simp only [flux,w,jet,pow_zero,one_mul,osc,mul_sum]
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum
    (fun m _=>(continuous_finsetSum _ (fun n _=> a m n)).intervalIntegrable ..),mul_sum]
  refine sum_congr rfl fun m _=>?_
  rw [intervalIntegral.integral_finsetSum (fun n _=>(a m n).intervalIntegrable ..),mul_sum]
  refine sum_congr rfl fun n _=>?_
  simp only [arc,avgJ_circle,show 2*2+2=6 by decide,w]
  simp_rw [mul_left_comm (pulse _ _ _ _) (chord _ _ _ _)]
  rw [intervalIntegral.integral_const_mul,chord]
  ring

theorem ringArc_drop {K:ℕ} (D N c:ℕ) (x:ℕ→ℂ) (b:ℕ→ℂ) (sk:4<2*K-1):
    ringArc K D N c x=(2*(π:ℂ))⁻¹ * ∫ t in -π..π,
      pulse K D 6 t * (flux N c x 0 (sin t)-∑ j∈range (5), b j*(sin t:ℂ)^j):=by
  rw [ringArc_flux]
  have pc:=pulse_cont K D 6
  have g (j:ℕ) : Continuous (fun t=> pulse K D 6 t*(b j*(sin t:ℂ)^j)):=by fun_prop
  simp only [mul_sub,mul_sum]
  have u:Continuous (fun t=> pulse K D 6 t * flux N c x 0 (sin t)):=pc.mul ((flux_cont N c x 0).comp continuous_sin)
  rw [intervalIntegral.integral_sub (u.intervalIntegrable ..)
    ((continuous_finsetSum _ (fun j _=> g j)).intervalIntegrable ..),
    intervalIntegral.integral_finsetSum (fun j _=>(g j).intervalIntegrable ..)]
  have e (j:ℕ) (hj:j∈range (5)):
      (∫ t in -π..π, pulse K D 6 t*(b j*(sin t:ℂ)^j))=0:=by
    have:=mem_range.mp hj
    simp_rw [mul_left_comm (pulse K D 6 _) (b j)]
    rw [intervalIntegral.integral_const_mul,pulse_moment D 6 (show j<2*K-1 by omega),mul_zero]
  rw [sum_eq_zero e,sub_zero]

theorem ringArc_norm (np:0< N) (cp:0< c) (kp:3≤ K) (dp:0< D) (x:ℕ→ℂ):
    ‖ringArc K D N c x‖≤24*fee N c x*(3*K+1:ℝ)*((D:ℝ)⁻¹)^5:=by
  obtain ⟨b,be⟩:=flux_approx np cp x
  rw [ringArc_drop D N c x b (by omega)]
  rw [show 24*fee N c x*(3*K+1:ℝ)*((D:ℝ)⁻¹)^5=
      24*fee N c x*((3*K+1:ℝ)*((D:ℝ)⁻¹)^4)/D by rw [div_eq_mul_inv];ring]
  apply gate_price dp
  intro t
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (be (sin t) (abs_sin_le_one t)) (norm_nonneg _)).trans
  rw [←mul_assoc,mul_comm ‖_‖,mul_assoc,mul_assoc (24*fee N c x)]
  have h:=(pulse_simple (show 0< K by omega) dp 2 t).2
  exact mul_le_mul_of_nonneg_left h (by have:=fee_pos N c x;positivity)

end Sieve
end YoungWu.Angle
end

-- AngleWideSum
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {K D N c:ℕ}
noncomputable def zetaWeight (c:ℕ):ℝ:=1/(c:ℝ)^(3/2:ℝ)
noncomputable def zetaPrice :ℝ:=24*16*π*(8*π)^2*∑' c:ℕ,zetaWeight c
noncomputable def volume (N:ℕ):ℝ:=(N:ℝ)^2*sqrt ((N:ℝ)*(1+log N))
noncomputable def off (K D N:ℕ) (x:ℕ→ℂ) : ℂ:=
  ∑m∈Ioc N (2*N),∑n∈Ioc N (2*N),x m*conj (x n)*series K D 2 m n

theorem vol_pos (N:ℕ):0≤ volume N:=by unfold volume;positivity
theorem zeta_pos :0≤ zetaPrice:=by unfold zetaPrice zetaWeight; positivity

theorem fee_eq (N c:ℕ) (x:ℕ→ℂ):
    fee N c x=16*π*(8*π)^2*volume N*Ltwo N x*zetaWeight c:=by
  rcases c.eq_zero_or_pos with h|cp
  · simp [h,fee,zetaWeight,Real.zero_rpow (by norm_num:(3/2:ℝ)≠0)]
  have cn:0<(c:ℝ):=by positivity
  have e: (c:ℝ)^(3/2:ℝ)=c*sqrt c:=by
    rw [sqrt_eq_rpow]
    rw [show (3/2:ℝ)=1+1/2 by norm_num, rpow_add cn,rpow_one]
  unfold fee volume stretch zetaWeight
  rw [e,mul_assoc (c:ℝ) (N:ℝ),sqrt_mul cn.le]
  have sn:0< sqrt c:=by positivity
  field_simp
  rw [sq_sqrt cn.le]
  <;> ring

theorem off_sum (hk:2≤ K) (D N:ℕ) (x:ℕ→ℂ):
    HasSum (fun c=> ringArc K D N c x) (off K D N x):=by
  unfold off ringArc
  exact hasSum_sum fun m _=> hasSum_sum fun n _=>
    (arc_summable hk D 2 m n).hasSum.mul_left _

theorem off_bound (hk:3≤ K) (dp:0< D) (np:0< N) (x:ℕ→ℂ):
    ‖off K D N x‖≤ zetaPrice*volume N*Ltwo N x*(3*K+1:ℝ)*((D:ℝ)⁻¹)^5:=by
  let A:=24*16*π*(8*π)^2*volume N*Ltwo N x*(3*K+1:ℝ)*((D:ℝ)⁻¹)^5
  have sum:Summable zetaWeight:=Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have est (c:ℕ):‖ringArc K D N c x‖≤ A*zetaWeight c:=by
    rcases c.eq_zero_or_pos with h|cp
    · simp [h,ringArc,arc_zero,zetaWeight,Real.zero_rpow (by norm_num:(3/2:ℝ)≠0)]
    refine (ringArc_norm np cp hk dp x).trans_eq ?_
    rw [fee_eq]
    unfold A
    ring
  have h:=(off_sum (by omega:2≤ K) D N x)
  rw [←h.tsum_eq]
  refine (norm_tsum_le_tsum_norm h.summable.norm).trans
    ((h.summable.norm.tsum_le_tsum est (sum.mul_left A)).trans_eq ?_)
  rw [tsum_mul_left]
  unfold A zetaPrice
  ring

end Sieve
end YoungWu.Angle
end

-- AngleWideBody
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {K D N:ℕ}

noncomputable def body (N:ℕ) (x:ℕ→ℂ) (w:ℕ):ℂ:=
  ∑m∈Ioc N (2*N),∑n∈Ioc N (2*N),x m*conj (x n)*pet w m n

noncomputable def trace (K N:ℕ) (x:ℕ→ℂ):ℝ:=
  ∑w∈Icc (2*K) (4*K),2*(w:ℝ)*(body N x w).re

theorem body_pos {w:ℕ} (wp:0< w) (N:ℕ) (x:ℕ→ℂ):
    0≤(body N x w).re:=
  positive wp (Ioc N (2*N)) id x (fun _ h=>(Nat.zero_le _).trans_lt (mem_Ioc.mp h).1)

theorem body_window (hk:2≤ K) (dp:0< D) (N:ℕ) (x:ℕ→ℂ):
    window K D 6 (body N x)=((3*K+1:ℕ):ℂ)*(Ltwo N x:ℂ)+off K D N x:=by
  unfold body
  rw [window_swap,off,Ltwo,Complex.ofReal_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun m hm=>?_
  have eq (n:ℕ) : window K D 6 (fun j=> x m*conj (x n)*pet j m n)=
      (if m=n then ((3*K+1:ℕ):ℂ)*(‖x m‖^2:ℝ) else 0) +
      x m*conj (x n)*series K D 2 m n:=by
    rw [window_mul,pet_window hk dp 2 m n,mul_add]
    congr 1
    split
    · subst n
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]
    · rw [mul_zero]
  rw [window_swap]
  simp only [eq,sum_add_distrib,sum_ite_eq,ite_eq_left hm]

theorem trace_le (hk:3≤ K) (np:0< N) (dp:0< D) (dk:6*D≤ K) (x:ℕ→ℂ):
    trace K N x≤8*K*((3*K+1:ℝ)*Ltwo N x+
      zetaPrice*volume N*Ltwo N x*(3*K+1:ℝ)*((D:ℝ)⁻¹)^5):=by
  have u:=window_re_lower (f:=body N x) dp (K:=K) (r:=6)
    (show K+6*D≤2*K by omega) le_rfl (fun j hj=> body_pos (by omega) N x)
  rw [body_window (by omega:2≤ K) dp,Complex.add_re] at u
  have eq:(((↑(3*K+1):ℂ))*(Ltwo N x:ℂ)).re=(3*K+1:ℝ)*Ltwo N x:=by
    push_cast
    simp
  rw [eq] at u
  have v:=u.trans (add_le_add le_rfl ((Complex.re_le_norm _).trans (off_bound hk dp np x)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (by positivity:0≤8*(K:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun w hw=> mul_le_mul_of_nonneg_right ?_ (body_pos (by
    have:=mem_Icc.mp hw;omega) N x)
  have:=mem_Icc.mp hw
  exact_mod_cast (show 2*w≤8*K by omega)

end Sieve
end YoungWu.Angle
end

-- AngleWideResult
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {K N:ℕ} {A:ℝ}

noncomputable def sievePrice :ℝ:=32+32*12^5*zetaPrice
theorem price_pos :0< sievePrice:=by
  have:=zeta_pos
  unfold sievePrice
  positivity

theorem trace_bound (hk:6≤ K) (np:0< N) (x:ℕ→ℂ):
    trace K N x≤(32*(K:ℝ)^2+32*12^5*zetaPrice*volume N/(K:ℝ)^3)*Ltwo N x:=by
  let D:=K/6
  have dp:0< D:=by unfold D;omega
  have kp:0< K:=by omega
  have u:K≤12*D:=by unfold D;omega
  have inv: ((D:ℝ)⁻¹)≤12/K:=by
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast u
  have k1:3*K+1≤4*(K:ℝ):=by exact_mod_cast (show 3*K+1≤4*K by omega)
  have a:=zeta_pos
  have b:=vol_pos N
  have d:=Ltwo_nonneg N x
  apply (trace_le (by omega:3≤ K) np dp (by unfold D;omega) x).trans
  calc
    _ ≤ 8*K*(4*K*Ltwo N x+zetaPrice*volume N*Ltwo N x*(4*K)*(12/(K:ℝ))^5):=by
      gcongr
    _ = _:=by field_simp;ring

theorem volume_bound (ap:1≤ A) (np:0< N) (na:(N:ℝ)≤(K:ℝ)^2*A):
    volume N≤(K:ℝ)^5*A^3*(1+log N):=by
  have lp:0≤ log N:=log_nonneg (by exact_mod_cast np)
  have m:0< A:=by linarith
  have h:sqrt ((N:ℝ)*(1+log N))≤ K*A*(1+log N):=by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow]
    apply mul_le_mul (na.trans ?_) (by nlinarith) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  unfold volume
  exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) na 2) h
    (by positivity) (by positivity)) (le_of_eq (by ring))

theorem trace_long (hk:6≤ K) (np:0< N) (ap:1≤ A) (na:(N:ℝ)≤(K:ℝ)^2*A) (x:ℕ→ℂ):
    trace K N x≤ sievePrice*(K:ℝ)^2*A^3*(1+log N)*Ltwo N x:=by
  have kp:0< K:=by omega
  have lp:0≤ log N:=log_nonneg (by exact_mod_cast np)
  have m:0< A:=by linarith
  have a:=zeta_pos
  have d:=Ltwo_nonneg N x
  apply (trace_bound hk np x).trans
  calc
    _ ≤ (32*(K:ℝ)^2*A^3*(1+log N) +
          32*12^5*zetaPrice*((K:ℝ)^5*A^3*(1+log N))/(K:ℝ)^3)*Ltwo N x:=by
      refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) d
      · exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ap (n:=3))).trans
          (le_mul_of_one_le_right (by positivity) (by linarith))
      · have v:=volume_bound ap np na
        gcongr
    _ = _:=by unfold sievePrice;field_simp

end Sieve
end YoungWu.Angle
end

-- AngleWideWeil
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {K D c n:ℕ}

theorem kl_seed (cp:0< c) (n:ℕ):
    ‖kl c n 1‖≤(c.divisors.card:ℝ)*sqrt c:=by
  letI:NeZero c:=⟨cp.ne'⟩
  rw [kl,dite_eq_right cp.ne']
  simpa using Erdos287.HolomorphicPoincare.norm_kloostermanSum_le_seed c n 1 (by decide)

theorem avg_uniform (kp:0< K) (dp:0< D) (X:ℝ):
    ‖avgJ K D 4 X‖≤(3*K+1:ℝ)/D:=by
  rw [avgJ_circle]
  refine gate_price dp ?_
  intro t
  rw [norm_mul,osc_norm,mul_one]
  exact (pulse_simple kp dp 1 t).1

theorem avg_power :
    ∃B:ℝ,0< B ∧ ∀{K D c n:ℕ} {a:ℝ},4≤ K→0< D→K≤8*D→0< c→0< n→0≤ a→a≤1→
      ‖avgJ K D 4 (ray (n^2) 1 c)‖≤ B*((n:ℝ)/K^2/c)^a:=by
  obtain ⟨T,tp,h⟩:=avgJ_decay 1
  refine ⟨32+T*32*(4*π*64),by positivity,?_⟩
  intro K D c n a kp dp dk cp np ap au
  have kp':0< K:=by omega
  have u:(3*K+1:ℝ)/D≤32:=by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show 3*K+1≤32*D by omega)
  have z:0<(n:ℝ)/K^2/c:=by positivity
  rcases le_total 1 ((n:ℝ)/K^2/c) with r|r
  · exact (avg_uniform kp' dp _).trans
      (u.trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_rpow r ap))))
  have e:ray (n^2) 1 c=4*π*n/c:=by
    simp [ray,sqrt_sq (show 0≤(n:ℝ) by positivity)]
  rw [e]
  apply (h dp (by omega:3*1<2*K-1) _ (by positivity)).trans
  have v:(K:ℝ)^2≤64*D^2:=by exact_mod_cast (show K^2≤64*D^2 by nlinarith)
  calc
    _ = T*((3*K+1:ℝ)/D)*(4*π*((n:ℝ)/D^2/c)):=by ring
    _ ≤ T*32*(4*π*((n:ℝ)/((K:ℝ)^2/64)/c)):=by
      have g:(K:ℝ)^2/64≤ D^2:=by linarith
      gcongr
    _ = T*32*(4*π*64)*((n:ℝ)/K^2/c):=by ring
    _ ≤ _:= mul_le_mul (le_add_of_nonneg_left (by norm_num))
      (by simpa using rpow_le_rpow_of_exponent_ge z r au) z.le (by positivity)

theorem avg_price {δ:ℝ} (dp:0<δ) (du:δ≤1/4):
    ∃B:ℝ,0< B ∧ ∀{K D c n:ℕ},4≤ K→0< D→K≤8*D→0< c→0< n→
      ‖arc K D 1 (n^2) 1 c‖≤ B*(sqrt n*(n:ℝ)^(2*δ)/K)*
        (1/(c:ℝ)^(1+δ)):=by
  obtain ⟨A,ap,h⟩:=avg_power
  obtain ⟨V,vp,ch⟩:=divisor_uniform dp
  refine ⟨(V+1)*2*π*A,by positivity,?_⟩
  intro K D c n hk hd kd cp np
  have kp:0< K:=by omega
  have cr:0<(c:ℝ):=by positivity
  have val:=h hk hd kd cp np (show 0≤1/2+2*δ by linarith) (by linarith)
  have one:1≤(K:ℝ):=by exact_mod_cast kp
  have b:((n:ℝ)/K^2/c)^(1/2+2*δ:ℝ)≤ sqrt n/K/sqrt c*((n:ℝ)/c)^(2*δ):=by
    rw [rpow_add (by positivity),←sqrt_eq_rpow,sqrt_div (by positivity),
      sqrt_div (by positivity),sqrt_sq (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply rpow_le_rpow (by positivity) _ (by positivity)
    gcongr
    exact div_le_self (by positivity) (one_le_pow₀ one)
  have w:‖kl c (n^2) 1‖≤(V+1)*(c:ℝ)^δ*sqrt c:=by
    refine (kl_seed cp _).trans (mul_le_mul_of_nonneg_right ((ch c c cp le_rfl).trans ?_) (by positivity))
    gcongr;linarith
  rw [arc,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right w (by positivity))
    (val.trans (mul_le_mul_of_nonneg_left b ap.le)) (by positivity) (by positivity)).trans_eq
  rw [div_rpow (by positivity) cr.le,rpow_add cr, rpow_one,show (c:ℝ)^(2*δ)=(c:ℝ)^δ*(c:ℝ)^δ by rw [two_mul,rpow_add cr]]
  field_simp

theorem seed_sum {δ:ℝ} (dp:0<δ) (du:δ≤1/4):
    ∃B:ℝ,0< B ∧ ∀{K D n:ℕ},4≤ K→0< D→K≤8*D→0< n→
      ‖series K D 1 (n^2) 1‖≤ B*(sqrt n*(n:ℝ)^(2*δ)/K):=by
  obtain ⟨A,ap,h⟩:=avg_price dp du
  let t:ℕ→ℝ:=fun c=>1/(c:ℝ)^(1+δ)
  have sm:Summable t:=Real.summable_one_div_nat_rpow.mpr (by linarith)
  have tn:0≤∑' c,t c:=tsum_nonneg fun c=> by unfold t;positivity
  refine ⟨A*(1+∑' c,t c),by positivity,?_⟩
  intro K D n hk hd kd np
  have u:=arc_summable (by omega:2≤ K) D 1 (n^2) 1
  refine (norm_tsum_le_tsum_norm u.norm).trans ?_
  have e(c:ℕ) : ‖arc K D 1 (n^2) 1 c‖≤ A*(sqrt n*(n:ℝ)^(2*δ)/K)*t c:=by
    rcases c.eq_zero_or_pos with z|cp
    · rw [z,arc_zero,norm_zero]
      unfold t;positivity
    exact h hk hd kd cp np
  refine (u.norm.tsum_le_tsum e (sm.mul_left _)).trans ?_
  rw [tsum_mul_left,mul_right_comm]
  gcongr;linarith

end Sieve
end YoungWu.Angle
end

-- AngleWidePoint
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Sieve

variable {p n w K D : ℕ}

noncomputable def point (K n:ℕ):ℝ:=
  ∑w∈Icc (2*K) (4*K),2*(w:ℝ)*(pet w n n).re

theorem point_window (kp:0< K) (np:0< n) (dp:0< D) (dk:4*D≤ K):
    point K n≤8*(K:ℝ)*(window K D 4 (fun w=> pet w n n)).re:=by
  have a:=window_re_lower (f:=fun w=> pet w n n) dp (K:=K) (r:=4)
    (show K+4*D≤2*K by omega) le_rfl (fun j hj=> pet_re_nonneg np (by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity:0≤8*(K:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun w hw=> mul_le_mul_of_nonneg_right ?_ (pet_re_nonneg np (by
    have:=mem_Icc.mp hw;omega))
  have:=mem_Icc.mp hw
  exact_mod_cast (show 2*w≤8*K by omega)

theorem point_one :
    ∃A:ℝ,0< A ∧ ∀{K:ℕ},4≤ K→point K 1≤ A*(K:ℝ)^2:=by
  obtain ⟨B,bp,h⟩:=seed_sum (by norm_num:(0:ℝ)<1/4) le_rfl
  refine ⟨8*(4+B),by positivity,?_⟩
  intro K hk
  have kp:0< K:=by omega
  have one:1≤(K:ℝ):=by exact_mod_cast kp
  let D:=K/4
  have dp:0< D:=by unfold D;omega
  have f:=point_window kp (by decide:0<1) dp (by unfold D; omega)
  rw [pet_window (by omega:2≤ K) dp 1,ite_eq_left rfl,Complex.add_re,Complex.natCast_re] at f
  have r:=h hk dp (by unfold D;omega) (by decide:0<1)
  simp only [one_pow,Nat.cast_one,sqrt_one,one_rpow,mul_one] at r
  have v: (series K D 1 1 1).re≤ B*(K:ℝ):=by
    exact (Complex.re_le_norm _).trans (r.trans (mul_le_mul_of_nonneg_left
      ((div_le_self (by norm_num) one).trans one) bp.le))
  refine f.trans ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg K)]

end Sieve
end YoungWu.Angle
end
