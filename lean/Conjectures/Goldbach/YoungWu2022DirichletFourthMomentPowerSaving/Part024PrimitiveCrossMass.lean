import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part020ReducedCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part021RayMean
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.NumberTheory.LSeries.SumCoeff
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual

-- PrimitiveCrossMass
section
open Finset Real
open scoped Classical
namespace YoungWu

open private fiber_card from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
open private reduced_ne ray_congruence from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

def hurwitzPrimitiveCross (z : (ℕ×ℕ)×(ℕ×ℕ)) := hurwitzReducedCross (hurwitzCrossProducts z)

def hurwitzPrimitiveCrossArea (z : (ℕ×ℕ)×(ℕ×ℕ)) : ℝ :=
  ((hurwitzPrimitiveCross z).1:ℝ)*(hurwitzPrimitiveCross z).2

private theorem unit_reduction {p N : ℕ} [Fact p.Prime] {z : (ℕ×ℕ)×(ℕ×ℕ)}
    (a : z.1∈hurwitzUnitRays p N) (b : z.2∈hurwitzUnitRays p N) (ne : z.1≠z.2)
    (s t : Bool) (eq : hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)) :
    let y := hurwitzPrimitiveCross z
    0<y.1 ∧ 0<y.2 ∧ y.1≠y.2 ∧
    (y.2:ZMod p)=(if s.xor t then -(y.1:ZMod p) else y.1) := by
  let x := hurwitzCrossProducts z
  let d := hurwitzCrossContent x
  let y := hurwitzPrimitiveCross z
  obtain ⟨h,k,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp a).1
  obtain ⟨h',k',_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp b).1
  have xp : 0<x.1 := Nat.mul_pos h k'
  have xq : 0<x.2 := Nat.mul_pos h' k
  obtain ⟨e1,e2⟩ := hurwitz_cross_reconstitute x
  change y.1*d=x.1 at e1
  change y.2*d=x.2 at e2
  have dx : (x.1:ZMod p)≠0 := by
    change ((z.1.1*z.2.2:ℕ):ZMod p)≠0
    rw [Nat.cast_mul]
    exact mul_ne_zero (mem_filter.mp a).2.1 (mem_filter.mp b).2.2
  have dd : (d:ZMod p)≠0 := by
    intro q;apply dx;rw [←e1,Nat.cast_mul,q,mul_zero]
  have neq : x.1≠x.2 := reduced_ne (mem_filter.mp a).1 (mem_filter.mp b).1 ne
  change 0<y.1 ∧ 0<y.2 ∧ _ ∧ _
  refine ⟨Nat.pos_of_mul_pos_right (e1.symm ▸ xp),Nat.pos_of_mul_pos_right (e2.symm ▸ xq),?_,?_⟩
  · intro h;exact neq (e1.symm.trans ((congrArg (fun i : ℕ => i*d) h).trans e2))
  · have q : (x.2:ZMod p)=(if s.xor t then -(x.1:ZMod p) else x.1) :=
      ray_congruence a b s t eq
    change (y.2:ZMod p)=(if s.xor t then -(y.1:ZMod p) else y.1)
    rw [←e1,←e2,Nat.cast_mul,Nat.cast_mul] at q
    by_cases st : s.xor t=true
    · rw [ite_eq_left st];rw [ite_eq_left st,←neg_mul] at q
      exact mul_right_cancel₀ dd q
    · rw [ite_eq_right st];rw [ite_eq_right st] at q
      exact mul_right_cancel₀ dd q

private theorem cross_area (z : (ℕ×ℕ)×(ℕ×ℕ)) : (hurwitzCrossProducts z).1*( (hurwitzCrossProducts z).2:ℝ)=
    hurwitzRayArea z.1*hurwitzRayArea z.2 := by simp [hurwitzCrossProducts,hurwitzRayArea];ring

theorem hurwitz_primitive_cross_mass {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (s t : Bool) {δ : ℝ},0≤δ →
    ∀ (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))), (∀ z∈S,
      z.1∈hurwitzUnitRays p (p^2) ∧ z.2∈hurwitzUnitRays p (p^2) ∧ z.1≠z.2 ∧
      hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t) ∧
      hurwitzPrimitiveCrossArea z≤(p:ℝ)^(2-2*δ)) →
    (∑ z∈S,1/sqrt (hurwitzRayArea z.1*hurwitzRayArea z.2))≤C*(p:ℝ)^(-δ+ε) := by
  let θ := ε/6
  have tp : 0<θ := by dsimp only [θ];linarith
  obtain ⟨B,b0,H⟩ := hurwitz_reduced_scalar_mass tp
  obtain ⟨D,d0,τ⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow tp
  let L := (1+6/θ)^6
  have l0 : 0≤L := by dsimp [L];positivity
  refine ⟨D^2*B*4*L,by positivity,?_⟩
  intro p _ s t δ dp S ok
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have p0 := zero_lt_one.trans_le p1
  let P := S.image hurwitzCrossProducts
  let f (x : ℕ×ℕ) := 1/sqrt ((x.1:ℝ)*x.2)
  have raw (x : ℕ×ℕ) (hx : x∈P) : 0<x.1 ∧ 0<x.2 ∧ x.1*x.2≤p^4 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,_,_,_⟩ := ok z hz
    obtain ⟨h,k,_,ar⟩ := hurwitz_second_ray_facts (mem_filter.mp a).1
    obtain ⟨h',k',_,br⟩ := hurwitz_second_ray_facts (mem_filter.mp b).1
    refine ⟨Nat.mul_pos h k',Nat.mul_pos h' k,?_⟩
    have g := Nat.mul_le_mul ar br
    change (z.1.1*z.2.2)*(z.2.1*z.1.2)≤_
    convert g using 1 <;> ring
  have sc := H p (s.xor t) dp P (by
    intro x hx
    obtain ⟨xp,xq,bound⟩ := raw x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,n,e,c⟩ := ok z hz
    obtain ⟨yp,yq,ny,ey⟩ := unit_reduction a b n s t e
    exact ⟨xp,(Nat.gcd_le_left _ xp).trans ((Nat.le_mul_of_pos_right _ xq).trans bound),yp,yq,ny,ey,c⟩)
  have group (x : ℕ×ℕ) (hx : x∈P) :
      (∑ z∈S.filter (fun z => hurwitzCrossProducts z=x),1/sqrt (hurwitzRayArea z.1*hurwitzRayArea z.2))≤
      (D^2*(p:ℝ)^(4*θ))*f x := by
    obtain ⟨xp,xq,bd⟩ := raw x hx
    have eq (z : _) (hz : z∈S.filter (fun z => hurwitzCrossProducts z=x)) :
        1/sqrt (hurwitzRayArea z.1*hurwitzRayArea z.2)=f x := by
      rw [←(mem_filter.mp hz).2,←cross_area]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by dsimp [f];positivity)
    apply le_trans (by exact_mod_cast fiber_card S xp xq : ((S.filter (fun z => hurwitzCrossProducts z=x)).card:ℝ)≤(x.1.divisors.card:ℝ)*x.2.divisors.card)
    apply (mul_le_mul (τ _ xp.ne') (τ _ xq.ne') (Nat.cast_nonneg _) (by positivity)).trans
    rw [show D*(x.1:ℝ)^θ*(D*(x.2:ℝ)^θ)=D^2*((x.1:ℝ)*x.2)^θ by rw [mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)];ring]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
    have bound : (x.1:ℝ)*x.2≤(p:ℝ)^4 := by exact_mod_cast bd
    exact (rpow_le_rpow (by positivity) bound tp.le).trans_eq (rpow_natCast_mul p0.le 4 θ).symm
  rw [←sum_fiberwise_of_maps_to (t:=P) (fun z hz => mem_image_of_mem hurwitzCrossProducts hz)
    (fun z => 1/sqrt (hurwitzRayArea z.1*hurwitzRayArea z.2))]
  apply (sum_le_sum group).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left sc (by positivity : 0≤D^2*(p:ℝ)^(4*θ))).trans
  have w1 : 1≤1+log (p:ℝ) := by linarith [log_nonneg p1]
  have logbd : 1+4*log (p:ℝ)≤4*(L*(p:ℝ)^θ) := by
    have h := (le_self_pow₀ w1 (by decide : 6≠0)).trans (hurwitz_log_six tp p1)
    dsimp only [L];linarith
  have ub := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left logbd b0) (rpow_nonneg p0.le (-δ+θ))
  apply (mul_le_mul_of_nonneg_left ub (by positivity : 0≤D^2*(p:ℝ)^(4*θ))).trans_eq
  rw [show -δ+ε=(4*θ+θ)+(-δ+θ) by dsimp [θ];ring,rpow_add p0 (4*θ+θ) (-δ+θ),rpow_add p0 (4*θ) θ];ring

end YoungWu
end

-- CoreCollision
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzHighDistinctRays (p : ℕ) :=
  (hurwitzRayPairs p (p^2)).filter (fun z => z.1≠z.2 ∧ ¬hurwitzSmallRay p z.1 ∧ ¬hurwitzSmallRay p z.2)

noncomputable def hurwitzCoreRayPairs (p : ℕ) :=
  (hurwitzHighDistinctRays p).filter (fun z => (p:ℝ)^(13/7:ℝ)<hurwitzPrimitiveCrossArea z)

theorem hurwitz_ray_bucket_partition (p N : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (P : ((ℕ×ℕ)×(ℕ×ℕ))→Prop) :
    hurwitzRayBucket p N (S.filter P)+hurwitzRayBucket p N (S.filter (fun z => ¬P z))=hurwitzRayBucket p N S := by
  classical
  unfold hurwitzRayBucket
  simp only [←sum_add_distrib]
  apply sum_congr rfl;intro s _
  apply sum_congr rfl;intro t _
  simp only [sum_filter]
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro z _
  by_cases h : P z <;> simp [h]

end YoungWu
end

-- CrossWindowGeometry
section
open Real Finset
open scoped Classical
namespace YoungWu

def hurwitzOutsideWindow (p : ℕ) (T q : ℝ) := q*T^2≤p ∨ (p:ℝ)*T^2≤q

private theorem geometric_mean {p q : ℝ} (h : 0<p) (k : 0<q) :
    sqrt (q/p)*min 1 (p/q)≤1 := by
  by_cases e : q≤p
  · apply (mul_le_of_le_one_right (sqrt_nonneg _) (min_le_left ..)).trans
    exact sqrt_le_one.mpr ((div_le_one h).mpr e)
  · have a : 1≤ sqrt (q/p) := one_le_sqrt.mpr ((one_le_div h).mpr (le_of_not_ge e))
    have b : 0<sqrt (q/p) := sqrt_pos.mpr (div_pos k h)
    rw [min_eq_right ((div_le_one k).mpr (le_of_not_ge e))]
    have id : sqrt (q/p)*(p/q)=1/sqrt (q/p) := by
      rw [eq_div_iff b.ne',mul_right_comm,←sq,sq_sqrt (div_nonneg k.le h.le)]
      field_simp
    rw [id];exact (div_le_one b).mpr a

private theorem geometric_tail {p q T : ℝ} (h : 0<p) (k : 0<q) (tp : 1≤T)
    (e : q*T^2≤p ∨ p*T^2≤q) : sqrt (q/p)*min 1 (p/q)≤1/T := by
  have t0 := zero_lt_one.trans_le tp
  rcases e with e|e
  · apply (mul_le_of_le_one_right (sqrt_nonneg _) (min_le_left ..)).trans
    apply (sqrt_le_left (by positivity)).mpr
    rw [div_pow,one_pow,div_le_div_iff₀ h (sq_pos_of_pos t0),one_mul]
    exact e
  · apply (mul_le_mul_of_nonneg_left (min_le_right 1 (p/q)) (sqrt_nonneg _)).trans
    have b : 0<sqrt (q/p) := sqrt_pos.mpr (div_pos k h)
    have tt : T≤ sqrt (q/p) := (Real.le_sqrt t0.le (div_nonneg k.le h.le)).mpr
      ((le_div_iff₀ h).mpr (by linarith only [e]))
    have one : sqrt (q/p)*(p/q)=1/sqrt (q/p) := by
      rw [eq_div_iff b.ne',mul_right_comm,←sq,sq_sqrt (div_nonneg k.le h.le)]
      field_simp
    rw [one];exact one_div_le_one_div_of_le t0 tt

theorem hurwitz_tail_product {p q r T : ℝ} (h : 0<p) (k : 0<q) (j : 0<r) (tp : 1≤T)
    (outside : (q*T^2≤p ∨ p*T^2≤q) ∨ (r*T^2≤p ∨ p*T^2≤r)) :
    (sqrt (q/p)*min 1 (p/q))*(sqrt (r/p)*min 1 (p/r))≤1/T := by
  have nonneg (x : ℝ) (x0 : 0<x) : 0≤ sqrt (x/p)*min 1 (p/x) :=
    mul_nonneg (sqrt_nonneg _) (le_min zero_le_one (div_nonneg h.le x0.le))
  rcases outside with a|a
  · exact (mul_le_mul (geometric_tail h k tp a) (geometric_mean h j) (nonneg r j) (by positivity)).trans_eq (mul_one _)
  · exact (mul_le_mul (geometric_mean h k) (geometric_tail h j tp a) (nonneg r j) zero_le_one).trans_eq (one_mul _)

theorem hurwitz_outside_pair_weight :
    ∃ D : ℝ,0≤D ∧ ∀ (p : ℕ) [Fact p.Prime] {z : (ℕ×ℕ)×(ℕ×ℕ)},
    z∈hurwitzRayPairs p (p^2) → ∀ (s t : Bool) {U V T : ℝ},0<U → 0<V → 1≤T →
    U*V≤hurwitzRayArea z.1*hurwitzRayArea z.2 →
    (hurwitzOutsideWindow p T (hurwitzRayArea z.1) ∨ hurwitzOutsideWindow p T (hurwitzRayArea z.2)) →
    ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖≤
      D*(1+log p)^2/T*((p:ℝ)/(U*V)) := by
  obtain ⟨C,c0,H⟩ := hurwitz_signed_ray_decay_strong
  refine ⟨C^2,sq_nonneg _,?_⟩
  intro p _ z hz s t U V T u0 v0 T1 bound outside
  have p0 := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  let q := hurwitzRayArea z.1
  let r := hurwitzRayArea z.2
  have pos {v : ℕ×ℕ} (h : v∈hurwitzUnitRays p (p^2)) : 0<hurwitzRayArea v := by
    obtain ⟨h,k,_,_⟩ := hurwitz_second_ray_facts (mem_filter.mp h).1
    exact Nat.cast_pos.mpr (Nat.mul_pos h k)
  obtain ⟨a,b⟩ := mem_product.mp hz
  have qp : 0<q := pos a
  have rp : 0<r := pos b
  let x := min 1 ((p:ℝ)/q)
  let y := min 1 ((p:ℝ)/r)
  let L := 1+log (p:ℝ)
  have l0 : 0≤L := by dsimp [L];linarith [log_nonneg p1]
  have x0 : 0≤x := le_min zero_le_one (div_nonneg p0.le qp.le)
  have W := mul_le_mul (H p a s) (H p b t) (norm_nonneg _) (mul_nonneg (div_nonneg (mul_nonneg c0 l0) (sqrt_nonneg q)) x0)
  have E := hurwitz_tail_product p0 qp rp T1 outside
  have root (v : ℝ) (vp : 0<v) : 1/sqrt v=(sqrt (v/(p:ℝ)))*sqrt (p:ℝ)/v := by
    rw [sqrt_div vp.le,div_mul_cancel₀ _ (sqrt_pos.mpr p0).ne',div_eq_div_iff (sqrt_pos.mpr vp).ne' vp.ne',one_mul,←sq,sq_sqrt vp.le]
  change _≤C^2*L^2/T*((p:ℝ)/(U*V))
  apply W.trans
  change C*L/sqrt q*x*(C*L/sqrt r*y)≤_
  rw [show C*L/sqrt q=C*L*(1/sqrt q) by ring,show C*L/sqrt r=C*L*(1/sqrt r) by ring,root q qp,root r rp]
  calc
    _ = C^2*L^2*((p:ℝ)/(q*r))*((sqrt (q/p)*x)*(sqrt (r/p)*y)) := by
      calc
        _ = C^2*L^2*((sqrt (p:ℝ))^2/(q*r))*((sqrt (q/p)*x)*(sqrt (r/p)*y)) := by ring
        _ = _ := by rw [sq_sqrt p0.le]
    _ ≤ C^2*L^2*((p:ℝ)/(q*r))*(1/T) := mul_le_mul_of_nonneg_left E (by positivity)
    _ ≤ _ := by
      have d := div_le_div_of_nonneg_left p0.le (mul_pos u0 v0) bound
      convert mul_le_mul_of_nonneg_left d (show 0≤C^2*L^2/T by positivity) using 1;ring

end YoungWu
end

-- RawBoxes
section
open Finset Real
open scoped Classical
namespace YoungWu

def HurwitzRawBoxEstimate (C : ℝ) (K : ℕ) := ∀ (p : ℕ) [Fact p.Prime] (s : Bool)
    {U V : ℝ},1/2≤V → V≤U → U≤(p:ℝ)^4 → (p:ℝ)^(13/7:ℝ)≤4*U*V →
    ∀ (P : Finset (ℕ×ℕ)), (∀ x∈P,U<(x.1:ℝ) ∧ (x.1:ℝ)≤2*U ∧ V<(x.2:ℝ) ∧ (x.2:ℝ)≤2*V ∧
      x.1≠x.2 ∧ (x.2:ZMod p)=(if s then -(x.1:ZMod p) else x.1)) →
    (∑ x∈P,(x.1.divisors.card:ℝ)*x.2.divisors.card) ≤ C*((U*V)/(p:ℝ))*(1+log p)^K

theorem hurwitz_raw_box_symm {C : ℝ} {K : ℕ} (H : HurwitzRawBoxEstimate C K)
    (p : ℕ) [Fact p.Prime] (s : Bool) {U V : ℝ} (u0 : 1/2≤U) (v0 : 1/2≤V)
    (up : U≤(p:ℝ)^4) (vp : V≤(p:ℝ)^4) (area : (p:ℝ)^(13/7:ℝ)≤4*U*V)
    (P : Finset (ℕ×ℕ)) (ok : ∀ x∈P,U<(x.1:ℝ) ∧ (x.1:ℝ)≤2*U ∧ V<(x.2:ℝ) ∧ (x.2:ℝ)≤2*V ∧
      x.1≠x.2 ∧ (x.2:ZMod p)=(if s then -(x.1:ZMod p) else x.1)) :
    (∑ x∈P,(x.1.divisors.card:ℝ)*x.2.divisors.card) ≤ C*((U*V)/(p:ℝ))*(1+log p)^K := by
  rcases le_total V U with vu|uv
  · exact H p s v0 vu up area P ok
  · let Q := P.image Prod.swap
    have a : (p:ℝ)^(13/7:ℝ)≤4*V*U := by linarith only [area]
    have h := H p s u0 uv vp a Q (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨l,r,l',r',n,e⟩ := ok y hy
      refine ⟨l',r',l,r,n.symm,?_⟩
      change (y.1:ZMod p)=(if s then -(y.2:ZMod p) else y.2)
      cases s <;> simp_all)
    have eq : (∑ x∈Q,(x.1.divisors.card:ℝ)*x.2.divisors.card)=(∑ x∈P,(x.1.divisors.card:ℝ)*x.2.divisors.card) := by
      have inj : Set.InjOn (Prod.swap : ℕ×ℕ → ℕ×ℕ) P := Prod.swap_injective.injOn
      unfold Q
      rw [sum_image inj]
      exact sum_congr rfl (fun x _ => mul_comm ..)
    rwa [eq,mul_comm V U] at h

private noncomputable def rawScale (i : ℕ) : ℝ := (2:ℝ)^i-1/2
private def rawLevel (z : (ℕ×ℕ)×(ℕ×ℕ)) := (Nat.log 2 (hurwitzCrossProducts z).1,Nat.log 2 (hurwitzCrossProducts z).2)

private theorem raw_scale (n : ℕ) (np : 0<n) :
    rawScale (Nat.log 2 n)<(n:ℝ) ∧ (n:ℝ)≤2*rawScale (Nat.log 2 n) := by
  let i := Nat.log 2 n
  have a : 2^i≤n := Nat.pow_log_le_self _ np.ne'
  have b : n+1≤2*(2^i) := by simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (b:=2) (by decide) n
  have ar : (2:ℝ)^i≤n := by exact_mod_cast a
  have br : (n:ℝ)+1≤2*(2:ℝ)^i := by exact_mod_cast b
  change (2:ℝ)^i-1/2<n ∧ (n:ℝ)≤2*((2:ℝ)^i-1/2)
  constructor <;> linarith

private theorem raw_positive {p : ℕ} [Fact p.Prime] {z : (ℕ×ℕ)×(ℕ×ℕ)} (mem : z∈hurwitzRayPairs p (p^2)) :
    let x := hurwitzCrossProducts z
    0<x.1 ∧ 0<x.2 ∧ x.1*x.2≤p^4 := by
  obtain ⟨a,b⟩ := mem_product.mp mem
  obtain ⟨h,k,_,ab⟩ := hurwitz_second_ray_facts (mem_filter.mp a).1
  obtain ⟨h',k',_,ab'⟩ := hurwitz_second_ray_facts (mem_filter.mp b).1
  refine ⟨Nat.mul_pos h k',Nat.mul_pos h' k,?_⟩
  change (z.1.1*z.2.2)*(z.2.1*z.1.2)≤p^4
  convert Nat.mul_le_mul ab ab' using 1 <;> ring

private theorem raw_contains {p : ℕ} [Fact p.Prime] {z : (ℕ×ℕ)×(ℕ×ℕ)} (mem : z∈hurwitzCoreRayPairs p) :
    let x := hurwitzCrossProducts z
    (p:ℝ)^(13/7:ℝ)≤(x.1:ℝ)*x.2 := by
  have b := (mem_filter.mp mem).2.le
  have c := hurwitz_cross_reconstitute (hurwitzCrossProducts z)
  let x := hurwitzCrossProducts z
  have x0 := (raw_positive (mem_filter.mp (mem_filter.mp mem).1).1).1
  have d1 : 1≤hurwitzCrossContent x := Nat.gcd_pos_of_pos_left _ x0
  have a := Nat.le_mul_of_pos_right (hurwitzReducedCross x).1 d1
  have k := Nat.le_mul_of_pos_right (hurwitzReducedCross x).2 d1
  change (hurwitzReducedCross x).1*hurwitzCrossContent x=x.1 ∧ (hurwitzReducedCross x).2*hurwitzCrossContent x=x.2 at c
  rw [c.1] at a
  rw [c.2] at k
  apply b.trans
  apply mul_le_mul (Nat.cast_le.mpr a) (Nat.cast_le.mpr k) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end YoungWu
end

-- RawBoxWindow
section
open Finset Real
open scoped Classical
namespace YoungWu

open private fiber_card from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
open private reduced_ne ray_congruence from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers


private def outside (p : ℕ) (T : ℝ) (z : (ℕ×ℕ)×(ℕ×ℕ)) :=
  hurwitzOutsideWindow p T (hurwitzRayArea z.1) ∨ hurwitzOutsideWindow p T (hurwitzRayArea z.2)

private theorem core_mem {p : ℕ} [Fact p.Prime] {z : (ℕ×ℕ)×(ℕ×ℕ)} (m : z∈hurwitzCoreRayPairs p) :
    z∈hurwitzRayPairs p (p^2) ∧ z.1≠z.2 :=
  ⟨(mem_filter.mp (mem_filter.mp m).1).1,(mem_filter.mp (mem_filter.mp m).1).2.1⟩

private theorem one_cell {C D : ℝ} {K : ℕ} (cb : HurwitzRawBoxEstimate C K) (d0 : 0≤D)
    (p : ℕ) [Fact p.Prime] (s t : Bool) {T : ℝ} (tp : 1≤T) (i : ℕ×ℕ) (Q : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (qf : ∀ z∈Q,z∈hurwitzCoreRayPairs p ∧ rawLevel z=i ∧ outside p T z ∧
      hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t))
    (Dbd : ∀ z∈Q,∀ {U V : ℝ},0<U → 0<V → U*V≤hurwitzRayArea z.1*hurwitzRayArea z.2 →
      ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖≤
        D*(1+log p)^2/T*((p:ℝ)/(U*V))) (c0 : 0≤C) :
    (∑ z∈Q,‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖) ≤
      D*C*(1+log p)^(K+2)/T := by
  have p0 := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have l0 : 0≤1+log (p:ℝ) := by linarith [log_nonneg p1]
  have t0 := zero_lt_one.trans_le tp
  rcases Q.eq_empty_or_nonempty with empty|non
  · rw [empty,sum_empty];positivity
  let U := rawScale i.1
  let V := rawScale i.2
  let P := Q.image hurwitzCrossProducts
  let f (z : (ℕ×ℕ)×(ℕ×ℕ)) := ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖
  have lo (n : ℕ) : 1/2≤rawScale n := by unfold rawScale;linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n)]
  have up := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (lo i.1)
  have vp := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (lo i.2)
  have box (z : (ℕ×ℕ)×(ℕ×ℕ)) (hz : z∈Q) :
      let x := hurwitzCrossProducts z
      U<(x.1:ℝ) ∧ (x.1:ℝ)≤2*U ∧ V<(x.2:ℝ) ∧ (x.2:ℝ)≤2*V := by
    have h := qf _ hz
    obtain ⟨a,b,_⟩ := raw_positive (core_mem h.1).1
    dsimp only [U,V]
    rw [←h.2.1]
    exact ⟨(raw_scale _ a).1,(raw_scale _ a).2,raw_scale _ b⟩
  obtain ⟨z,hz⟩ := non
  let x := hurwitzCrossProducts z
  obtain ⟨xp,xq,cap⟩ := raw_positive (core_mem (qf z hz).1).1
  obtain ⟨au,ua,av,va⟩ := box z hz
  have bound1 : U≤(p:ℝ)^4 := au.le.trans (by exact_mod_cast (Nat.le_mul_of_pos_right _ xq).trans cap)
  have bound2 : V≤(p:ℝ)^4 := av.le.trans (by exact_mod_cast (Nat.le_mul_of_pos_left _ xp).trans cap)
  have area : (p:ℝ)^(13/7:ℝ)≤4*U*V := (raw_contains (qf z hz).1).trans
    ((mul_le_mul ua va (Nat.cast_nonneg _) (by linarith)).trans_eq (by ring))
  have math := hurwitz_raw_box_symm cb p (s.xor t) (lo _) (lo _) bound1 bound2 area P (by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,c,e⟩ := box v hv
    have g := qf _ hv
    obtain ⟨mem,ne⟩ := core_mem g.1
    obtain ⟨r,w⟩ := mem_product.mp mem
    exact ⟨a,b,c,e,reduced_ne (mem_filter.mp r).1 (mem_filter.mp w).1 ne,ray_congruence r w s t g.2.2.2⟩)
  let B := D*(1+log p)^2/T*((p:ℝ)/(U*V))
  have B0 : 0≤B := by dsimp [B];positivity
  have point (v : _) (hv : v∈Q) : f v≤B := by
    obtain ⟨a,_,b,_⟩ := box v hv
    apply Dbd _ hv up vp
    rw [←cross_area]
    exact mul_le_mul a.le b.le vp.le (Nat.cast_nonneg _)
  have group (x : ℕ×ℕ) (hx : x∈P) : (∑ v∈Q.filter (fun v => hurwitzCrossProducts v=x),f v) ≤
      (x.1.divisors.card:ℝ)*x.2.divisors.card*B := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,_⟩ := raw_positive (core_mem (qf _ hv).1).1
    apply (sum_le_sum (fun v hv => point v (mem_filter.mp hv).1)).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ B0
    exact_mod_cast fiber_card Q a b
  change (∑ v∈Q,f v)≤_
  rw [←sum_fiberwise_of_maps_to (t:=P) (fun v hv => mem_image_of_mem hurwitzCrossProducts hv) f]
  apply (sum_le_sum group).trans
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right math B0).trans_eq
  dsimp only [B]
  rw [pow_add]
  dsimp only [U,V] at *
  field_simp

private theorem level_budget (p : ℕ) [Fact p.Prime] : (Nat.log 2 (p^4):ℝ)+1≤(1+4/log 2)*(1+log (p:ℝ)) := by
  have pp := (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  have l2 := log_pos (by norm_num : 1<(2:ℝ))
  have pu : (2:ℝ)^(Nat.log 2 (p^4))≤(p:ℝ)^4 := by exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 4 pp.ne')
  have h := log_le_log (by positivity) pu
  rw [log_pow,log_pow] at h
  have k := (le_div_iff₀ l2).mpr h
  have nn : (Nat.log 2 (p^4):ℝ)≤4*log p/log 2 := by simpa using k
  rw [show (1+4/log 2)*(1+log (p:ℝ))=1+4/log 2+log p+4*log p/log 2 by ring]
  linarith only [nn,log_nonneg p1,div_nonneg (by norm_num : (0:ℝ)≤4) l2.le]

theorem hurwitz_outside_raw_boxes {C : ℝ} {K : ℕ} (c0 : 0≤C) (cb : HurwitzRawBoxEstimate C K) :
    ∃ A : ℝ,0≤A ∧ ∀ (p : ℕ) [Fact p.Prime] {T : ℝ},1≤T →
    ∀ (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))), (∀ z∈S,z∈hurwitzCoreRayPairs p ∧
      (hurwitzOutsideWindow p T (hurwitzRayArea z.1) ∨ hurwitzOutsideWindow p T (hurwitzRayArea z.2))) →
    hurwitzRayAbsoluteBucket p (p^2) S≤A*(1+log p)^(K+4)/T := by
  obtain ⟨D,d0,H⟩ := hurwitz_outside_pair_weight
  let b := 1+4/log (2:ℝ)
  have bp : 0≤b := by dsimp [b];positivity [log_pos (by norm_num : 1<(2:ℝ))]
  refine ⟨4*b^2*D*C,by positivity,?_⟩
  intro p _ T tp S ok
  let I := range (Nat.log 2 (p^4)+1)
  let G := I×ˢI
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  let L := 1+log (p:ℝ)
  have l0 : 0≤L := by dsimp [L];linarith [log_nonneg p1]
  have size : (G.card:ℝ)≤b^2*L^2 := by
    have d : (G.card:ℝ)=((Nat.log 2 (p^4):ℝ)+1)^2 := by dsimp [G,I];simp [card_product];ring
    rw [d,←mul_pow];exact pow_le_pow_left₀ (by positivity) (level_budget p) 2
  have row (s t : Bool) :
      (∑ z∈S.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)),
        ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖)≤
        b^2*D*C*L^(K+4)/T := by
    let Q := S.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t))
    let f (z : (ℕ×ℕ)×(ℕ×ℕ)) := ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t)‖
    have into (z : _) (hz : z∈Q) : rawLevel z∈G := by
      obtain ⟨a,b,ab⟩ := raw_positive (core_mem (ok z (mem_filter.mp hz).1).1).1
      apply mem_product.mpr
      exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) ((Nat.le_mul_of_pos_right _ b).trans ab))),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) ((Nat.le_mul_of_pos_left _ a).trans ab)))⟩
    have cell (i : ℕ×ℕ) : (∑ z∈Q.filter (fun z => rawLevel z=i),f z)≤D*C*L^(K+2)/T := by
      let E := Q.filter (fun z => rawLevel z=i)
      have facts (z : _) (hz : z∈E) := ok z (mem_filter.mp (mem_filter.mp hz).1).1
      apply one_cell cb d0 p s t tp i E (fun z hz => ⟨(facts z hz).1,(mem_filter.mp hz).2,(facts z hz).2,(mem_filter.mp (mem_filter.mp hz).1).2⟩) _ c0
      intro z hz U V up vp bd
      exact H p (core_mem (facts z hz).1).1 s t up vp tp bd (facts z hz).2
    change (∑ z∈Q,f z)≤_
    rw [←sum_fiberwise_of_maps_to (t:=G) into f]
    apply (sum_le_sum (fun i _ => cell i)).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right size (by positivity : 0≤D*C*L^(K+2)/T)).trans_eq
    rw [show K+4=(K+2)+2 by omega,pow_add L (K+2) 2];ring
  unfold hurwitzRayAbsoluteBucket
  apply (sum_le_sum (fun s _ => sum_le_sum (fun t _ => row s t))).trans_eq
  simp only [Fintype.sum_bool];dsimp only [L];ring

end YoungWu
end

-- MellinRayWeights
section
open Finset Real
namespace YoungWu
open private tail_formula tail_pos from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part021RayMean

noncomputable def hurwitzMellinParityWeight (κ p : ℕ) (v : ℕ×ℕ) : ℂ :=
  hurwitzRadialIntegral κ (hurwitzRayArea v/p)/(sqrt (hurwitzRayArea v):ℂ)

noncomputable def hurwitzMellinSignedRayWeight (p : ℕ) (i : HurwitzSignedRay) : ℂ :=
  let M := fun κ => hurwitzMellinParityWeight κ p i.1
  if i.2 then (M 0-M 1)/2 else (M 0+M 1)/2

theorem hurwitz_signed_ray_l1 :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Bool),
      (∑ v∈hurwitzUnitRays p (p^2),‖hurwitzSignedRayWeight p (p^2) (v,s)‖)≤C*p*(1+log (p:ℝ))^3 := by
  obtain ⟨C,cp,E⟩ := hurwitz_signed_ray_decay
  refine ⟨4*C,by positivity,fun p _ s => ?_⟩
  let S := hurwitzUnitRays p (p^2)
  let W := 1+log (p:ℝ)
  have pp := (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  have w1 : 1≤W := by dsimp [W];linarith [log_nonneg p1]
  have sub : S⊆hurwitzProductRegion (p^2) (p^2) := by
    intro v hv
    obtain ⟨h,k,c,q⟩ := hurwitz_second_ray_facts (mem_filter.mp hv).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h,(Nat.le_mul_of_pos_right _ k).trans q⟩,
      mem_Icc.mpr ⟨k,(Nat.le_mul_of_pos_left _ h).trans q⟩⟩,c,q⟩
  have upper (v : ℕ×ℕ) (hv : v∈S) : ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤(C*W*p)*((v.1:ℝ)*v.2)⁻¹ := by
    obtain ⟨h,k,_,cap⟩ := hurwitz_second_ray_facts (mem_filter.mp hv).1
    let q := hurwitzRayArea v
    have qpos : 0<q := Nat.cast_pos.mpr (Nat.mul_pos h k)
    have root := sqrt_pos.mpr qpos
    have hi : sqrt q≤p := (sqrt_le_sqrt (show q≤(p:ℝ)^2 by dsimp [q,hurwitzRayArea];exact_mod_cast cap)).trans_eq (sqrt_sq (Nat.cast_nonneg p))
    have e := E p hv s
    apply e.trans ((mul_le_of_le_one_right (by positivity : 0≤C*W/sqrt q) (min_le_left ..)).trans ?_)
    have qeq : (v.1:ℝ)*v.2=q := (Nat.cast_mul ..).symm
    rw [qeq]
    have id : C*W/sqrt q=C*W*sqrt q/q := by
      apply (div_eq_div_iff root.ne' qpos.ne').mpr
      linear_combination -(C*W)*(sq_sqrt qpos.le)
    rw [id,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) qpos.le
  apply (sum_le_sum upper).trans
  rw [←mul_sum]
  have h := hurwitz_product_harmonic sub
  rw [Nat.cast_pow,log_pow] at h
  have b : (1+2*log (p:ℝ))^2≤(2*W)^2 := by
    apply pow_le_pow_left₀ (by linarith [log_nonneg p1]);dsimp [W];linarith
  exact (mul_le_mul_of_nonneg_left (h.trans (by exact_mod_cast b)) (by positivity : 0≤C*W*p)).trans_eq (by dsimp [W];ring)

theorem hurwitz_mellin_signed_ray_l1_tail {B : ℝ} (bp : 0≤B) :
    ∃ D : ℝ,0≤D ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Bool),
      (∑ v∈hurwitzUnitRays p (p^2),‖hurwitzSignedRayWeight p (p^2) (v,s)-hurwitzMellinSignedRayWeight p (v,s)‖)≤D*(p:ℝ)^(-B) := by
  obtain ⟨A,ap,even⟩ := hurwitz_finite_radial_tail 0 (by norm_num : (0:ℝ)<1) bp
  obtain ⟨C,cp,odd⟩ := hurwitz_finite_radial_tail 1 (by norm_num : (0:ℝ)<1) bp
  let M := ∑' z,hurwitzRayTailWeight z
  have m0 : 0≤M := tsum_nonneg tail_pos
  refine ⟨((A+C)/2)*M,by positivity,fun p _ s => ?_⟩
  let S := hurwitzUnitRays p (p^2)
  let E := (p:ℝ)^(-B)
  have e0 : 0≤E := rpow_nonneg (Nat.cast_nonneg _) _
  have nn : ⌊(p:ℝ)^(1+(1:ℝ))⌋₊=p^2 := by rw [show 1+(1:ℝ)=2 by norm_num,rpow_two,←Nat.cast_pow,Nat.floor_natCast]
  have pair (v : ℕ×ℕ) (hv : v∈S) :
      ‖hurwitzSignedRayWeight p (p^2) (v,s)-hurwitzMellinSignedRayWeight p (v,s)‖≤(((A+C)/2)*E)*hurwitzRayTailWeight v := by
    have mem := (mem_filter.mp hv).1
    let W := hurwitzSecondRadialWeight p (p^2) v
    let G (κ : ℕ) := hurwitzMellinParityWeight κ p v
    let Q := hurwitzRayTailWeight v
    have e := even p (v:=v)
    have o := odd p (v:=v)
    dsimp only at e o
    rw [nn] at e o
    have H := add_le_add (e mem) (o mem)
    have q : ((v.1:ℝ)*v.2)=hurwitzRayArea v := (Nat.cast_mul ..).symm
    rw [←tail_formula,q] at H
    change ‖W 0-G 0‖+‖W 1-G 1‖≤A*E*Q+C*E*Q at H
    let U := W 0-G 0
    let V := W 1-G 1
    have eq : hurwitzSignedRayWeight p (p^2) (v,s)-hurwitzMellinSignedRayWeight p (v,s)=
        (if s then U-V else U+V)/2 := by
      cases s <;> simp only [hurwitzSignedRayWeight,hurwitzMellinSignedRayWeight,Bool.false_eq_true,ite_false,ite_true,U,V,W,G] <;> ring
    rw [eq,norm_div,Complex.norm_ofNat]
    have n : ‖if s then U-V else U+V‖≤‖U‖+‖V‖ := by cases s <;> first | exact norm_add_le .. | exact norm_sub_le ..
    exact (div_le_div_of_nonneg_right (n.trans H) (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp only [Q];ring)
  apply (sum_le_sum pair).trans
  rw [←mul_sum]
  have bound := hurwitz_ray_tail_summable.sum_le_tsum S (fun a _ => tail_pos a)
  exact (mul_le_mul_of_nonneg_left bound (by positivity : 0≤((A+C)/2)*E)).trans_eq (by dsimp only [M,E];ring)

end YoungWu
end

-- SharpRayWeight
section
open Real Finset
namespace YoungWu

private theorem mellin_envelope (κ : ℕ) {J : ℝ} (j0 : 0≤J) :
    ∃ C : ℝ,0≤C ∧ ∀ {y : ℝ},0<y →
      ‖hurwitzRadialIntegral κ y‖≤C*(1+max 0 (log y⁻¹))*min 1 (y⁻¹^J) := by
  obtain ⟨A,ap,N⟩ := hurwitz_radial_near_derivative κ (by norm_num : (0:ℝ)<1/4) (by norm_num)
  obtain ⟨B,bp,F⟩ := hurwitz_radial_far_derivative κ J
  let C := A+B+‖hurwitzRadialConstant κ‖+1
  have c1 : 1≤C := by dsimp [C];linarith [norm_nonneg (hurwitzRadialConstant κ)]
  refine ⟨C,by linarith,fun {y} yp => ?_⟩
  rw [log_inv]
  by_cases lo : y≤1
  · have il : 1≤y⁻¹ := by rwa [one_le_inv₀ yp]
    have ly := log_nonpos yp.le lo
    rw [max_eq_right (neg_nonneg.mpr ly),min_eq_left (one_le_rpow il j0),mul_one]
    have E := (N yp).2.1
    have wt := rpow_le_one yp.le lo (by norm_num : (0:ℝ)≤1/4)
    have z := norm_add_le (hurwitzRadialIntegral κ y-(hurwitzRadialConstant κ-(log y:ℂ))) (hurwitzRadialConstant κ-(log y:ℂ))
    rw [sub_add_cancel] at z
    have v := norm_sub_le (hurwitzRadialConstant κ) (log y:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos ly] at v
    apply z.trans
    have g := (add_le_add (E.trans (mul_le_of_le_one_right ap wt)) v)
    exact g.trans (by dsimp only [C] at *;nlinarith [mul_nonneg (sub_nonneg.mpr c1) (neg_nonneg.mpr ly)])
  · have yi := le_of_not_ge lo
    have il : y⁻¹≤1 := by rwa [inv_le_one₀ yp]
    rw [max_eq_left (neg_nonpos.mpr (log_nonneg yi)),add_zero,mul_one,min_eq_right (rpow_le_one (inv_nonneg.mpr yp.le) il j0),←rpow_neg_eq_inv_rpow]
    exact (F yi).2.1.trans (mul_le_mul_of_nonneg_right (by dsimp [C];linarith [norm_nonneg (hurwitzRadialConstant κ)]) (rpow_nonneg yp.le _))

private theorem finite_parity_envelope (κ : ℕ) {J : ℝ} (j0 : 0≤J) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {v : ℕ×ℕ},v∈hurwitzUnitRays p (p^2) →
      let q := hurwitzRayArea v
      ‖hurwitzSecondRadialWeight p (p^2) v κ‖≤C*(1+max 0 (log ((p:ℝ)/q)))/sqrt q*min 1 (((p:ℝ)/q)^J) := by
  obtain ⟨A,ap,N⟩ := mellin_envelope κ j0
  obtain ⟨D,dp,T⟩ := hurwitz_finite_radial_tail κ (by norm_num : (0:ℝ)<1) j0
  refine ⟨A+D,by positivity,?_⟩
  intro p _ v hv q
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have ray := (mem_filter.mp hv).1
  obtain ⟨a,b,_,cap⟩ := hurwitz_second_ray_facts ray
  have qp : 0<q := Nat.cast_pos.mpr (Nat.mul_pos a b)
  have q1 : 1≤q := by dsimp [q,hurwitzRayArea];exact_mod_cast Nat.mul_pos a b
  have q2 : q≤(p:ℝ)^2 := by dsimp [q,hurwitzRayArea];exact_mod_cast cap
  have qr : (v.1:ℝ)*v.2=q := (Nat.cast_mul ..).symm
  have sqp := sqrt_pos.mpr qp
  let r := (p:ℝ)/q
  let L := 1+max 0 (log r)
  let V := min 1 (r^J)
  have l1 : 1≤L := by dsimp [L];linarith [le_max_left (0:ℝ) (log r)]
  have rp : 0<r := div_pos pp qp
  have v0 : 0≤V := le_min zero_le_one (rpow_nonneg rp.le _)
  have vi : (p:ℝ)^(-J)≤V := by
    apply le_min (rpow_le_one_of_one_le_of_nonpos p1 (neg_nonpos.mpr j0))
    rw [rpow_neg_eq_inv_rpow]
    apply rpow_le_rpow (inv_nonneg.mpr pp.le) _ j0
    change (p:ℝ)⁻¹≤p/q
    rw [le_div_iff₀ qp,←div_eq_inv_mul,div_le_iff₀ pp]
    simpa only [pow_two] using q2
  have si : (q^2)⁻¹≤(sqrt q)⁻¹ := by
    apply inv_anti₀ sqp
    have sx : sqrt q≤q := sqrt_le_iff.mpr ⟨qp.le,by nlinarith [mul_nonneg qp.le (sub_nonneg.mpr q1)]⟩
    exact (sx : sqrt q≤q).trans (by nlinarith)
  have nn : ⌊(p:ℝ)^(1+(1:ℝ))⌋₊=p^2 := by rw [show 1+(1:ℝ)=2 by norm_num,rpow_two,←Nat.cast_pow,Nat.floor_natCast]
  have t := T p (v:=v)
  dsimp only at t
  rw [nn,qr] at t
  have n := N (div_pos qp pp)
  rw [inv_div] at n
  let f := hurwitzRadialIntegral κ (q/p)/(sqrt q:ℂ)
  have f0 : ‖f‖≤A*L/sqrt q*V := by
    dsimp only [f];rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg sqp.le]
    exact (div_le_div_of_nonneg_right n sqp.le).trans_eq (by dsimp [L,V,r];ring)
  have er := (t ray).trans (mul_le_mul (mul_le_mul_of_nonneg_left vi dp) si (by positivity) (by positivity))
  have main := norm_add_le (hurwitzSecondRadialWeight p (p^2) v κ-f) f
  rw [sub_add_cancel] at main
  apply main.trans ((add_le_add er f0).trans ?_)
  calc
    _ ≤ D*V*(sqrt q)⁻¹*L+A*L/sqrt q*V := by exact add_le_add (le_mul_of_one_le_right (by positivity : 0≤D*V*(sqrt q)⁻¹) l1) le_rfl
    _ = _ := by dsimp only [V,L,r];ring

theorem hurwitz_signed_ray_sharp_decay {J : ℝ} (j0 : 0≤J) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {v : ℕ×ℕ},v∈hurwitzUnitRays p (p^2) → ∀ s : Bool,
      let q := hurwitzRayArea v
      ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤C*(1+max 0 (log ((p:ℝ)/q)))/sqrt q*min 1 (((p:ℝ)/q)^J) := by
  obtain ⟨A,ap,N⟩ := finite_parity_envelope 0 j0
  obtain ⟨B,bp,M⟩ := finite_parity_envelope 1 j0
  refine ⟨(A+B)/2,by positivity,fun p _ {v} hv s => ?_⟩
  have a := add_le_add (N p hv) (M p hv)
  cases s
  · simp only [hurwitzSignedRayWeight,Bool.false_eq_true,ite_false,norm_div,Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right ((norm_add_le ..).trans a) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  · simp only [hurwitzSignedRayWeight,ite_true,norm_div,Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right ((norm_sub_le ..).trans a) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end YoungWu
end

-- CoreWindowBound
section
open Finset Real
open scoped Classical
namespace YoungWu

private theorem absolute_split (p N : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (P : ((ℕ×ℕ)×(ℕ×ℕ))→Prop) :
    hurwitzRayAbsoluteBucket p N (S.filter P)+hurwitzRayAbsoluteBucket p N (S.filter (fun z=>¬P z))=
    hurwitzRayAbsoluteBucket p N S := by
  unfold hurwitzRayAbsoluteBucket
  simp only [←sum_add_distrib]
  apply sum_congr rfl;intro s _
  apply sum_congr rfl;intro t _
  simp only [sum_filter]
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro z _
  by_cases m : P z <;> simp [m]

end YoungWu
end

-- CoreShape
section
open Finset Real
namespace YoungWu

theorem hurwitz_raw_box_uniform : ∃ C : ℝ,∃ K : ℕ,0≤C ∧ HurwitzRawBoxEstimate C K := by
  obtain ⟨C,K,c0,H⟩ := hurwitz_shifted_tau_box
  exact ⟨C,K,c0,fun p _ s {U V} => H p s U V⟩

end YoungWu
end

-- CoreQuadratic
section
open Real Filter Finset
open scoped Topology
namespace YoungWu

private noncomputable def x (p : Nat.Primes) : ℝ := log (p.val:ℝ)

theorem hurwitz_prime_error_bounded {F : (p : ℕ) → [Fact p.Prime] → ℝ} (E : HurwitzPrimeError F) :
    ∃ D : ℝ,0≤D ∧ ∀ (p : ℕ) [Fact p.Prime],3≤p → |F p|≤D := by
  obtain ⟨D,d0,H⟩:= E (1/14) (by norm_num)
  exact ⟨D,d0.le,fun p _ hp=>by simpa using H p hp⟩

end YoungWu
end

-- DiagonalCubicModel
section
open Finset Real Filter
open scoped Topology
namespace YoungWu

noncomputable def hurwitzParityModelCoeffs (κ : ℕ) := let u:=hurwitzRadialConstant κ
  hurwitzRayMean u.re 1 u.im

noncomputable def hurwitzDiagonalModelCoeffs (i : Fin 5) :=
  (hurwitzParityModelCoeffs 0 i+hurwitzParityModelCoeffs 1 i)/2

end YoungWu
end

-- CentralCubicCoefficient
section
open Real Filter Finset
open scoped Topology
namespace YoungWu

theorem hurwitz_diagonal_model_four : hurwitzDiagonalModelCoeffs 4=1/(2*π^2) := by
  simp only [hurwitzDiagonalModelCoeffs,hurwitzParityModelCoeffs,hurwitz_ray_mean_four]
  norm_num [hurwitzRayHyperbolicLeading];ring

end YoungWu
end

-- CubicGammaValue
section
open Complex
namespace YoungWu

private theorem gamma_log (s : ℂ) (hs : 0<s.re) :
    2*logDeriv Gammaℝ s=digamma (s/2)-Complex.log (Real.pi:ℂ) := by
  have sn (m : ℕ) : s/2≠-(m:ℂ) := by
    intro e;have h:=congrArg Complex.re e
    simp at h
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have pn : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have pd := ((hasDerivAt_id' s).neg.div_const 2).const_cpow (Or.inl pn)
  have pd0 : (Real.pi:ℂ)^(-s/2)≠0 := by simp [Complex.cpow_eq_zero_iff,pn]
  have gd := (hasDerivAt_id' s).div_const 2
  have gg := (differentiableAt_Gamma _ sn).comp s gd.differentiableAt
  rw [show Gammaℝ=(fun z : ℂ => (Real.pi:ℂ)^(-z/2)*Gamma (z/2)) from rfl,
    logDeriv_fun_mul (f:=fun z : ℂ => (Real.pi:ℂ)^(-z/2)) (g:=fun z:ℂ=>Gamma (z/2)) s pd0 (Gamma_ne_zero sn) pd.differentiableAt gg,
    gd.logDeriv_Gamma sn,logDeriv_apply]
  have e : deriv (fun z : ℂ=>(Real.pi:ℂ)^(-z/2)) s=(Real.pi:ℂ)^(-s/2)*Complex.log (Real.pi:ℂ)*(-1/2) := pd.deriv
  rw [e]
  field_simp [pd0];ring

private theorem radial_numerator_derivative (κ : ℕ) :
    deriv (hurwitzSecondNumerator κ 1) 0=2*logDeriv Gammaℝ (1/2+(κ:ℂ)) := by
  let s : ℂ := 1/2+κ
  have sp : 0<s.re := by dsimp [s];simp;linarith [Nat.cast_nonneg (α:=ℝ) κ]
  have gn := Gammaℝ_ne_zero_of_re_pos sp
  have gd : DifferentiableAt ℂ Gammaℝ s := by
    simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv s).inv (inv_ne_zero gn)
  have g : HasDerivAt (fun z : ℂ=>Gammaℝ (s+z)) (deriv Gammaℝ s) 0 := by
    simpa only [Function.comp_def,mul_one,add_zero] using (show HasDerivAt Gammaℝ (deriv Gammaℝ (s+0)) (s+0) by simpa using gd.hasDerivAt).comp 0 ((hasDerivAt_id' (0:ℂ)).const_add s)
  have e := (((hasDerivAt_id' (0:ℂ)).pow 2).cexp).mul ((g.div_const (Gammaℝ s)).pow 2)
  have E : hurwitzSecondNumerator κ 1=(fun z : ℂ => Complex.exp (z^2)*(Gammaℝ (s+z)/Gammaℝ s)^2) := by
    funext z;simp only [hurwitzSecondNumerator,Complex.ofReal_one,Complex.one_cpow,mul_one,s]
    ring_nf
  rw [E];change deriv _ (0:ℂ)=2*logDeriv Gammaℝ s
  refine e.deriv.trans ?_
  simp [logDeriv_apply,gn]

end YoungWu
end

-- CubicZetaValue
section
open Real Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_stieltjes_zero_eq : hurwitzStieltjes 0=Real.eulerMascheroniConstant := by
  obtain ⟨D,_,H⟩:=hurwitz_log_error_bounds
  have R : Tendsto (fun n : ℕ=>(harmonic n:ℝ)-log n-hurwitzStieltjes 0) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n : ℕ=>D*(n:ℝ)⁻¹) _
      (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul D)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := (H 0 (by omega)).1 (n:ℝ) (by exact_mod_cast hn)
    simpa [Real.norm_eq_abs,hurwitzUpperLogError,hurwitzLogHarmonic,hurwitzLogTerm,hurwitzLogPrimitive,hurwitzLogEnvelope,
      harmonic_eq_sum_Icc,div_eq_mul_inv] using h
  exact tendsto_nhds_unique (show Tendsto (fun n : ℕ=>(harmonic n:ℝ)-log n) atTop (𝓝 (hurwitzStieltjes 0)) by
    simpa using R.add_const (hurwitzStieltjes 0)) tendsto_harmonic_sub_log

theorem hurwitz_moebius_log_density :
    HasSum (fun n : ℕ=>(ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2*log n)
      ((deriv riemannZeta 2/(riemannZeta 2)^2).re) := by
  let f (n : ℕ) : ℂ := ArithmeticFunction.moebius n
  have ab : LSeries.abscissaOfAbsConv f<(2:ℂ).re := by
    rw [show LSeries.abscissaOfAbsConv f=1 from ArithmeticFunction.abscissaOfAbsConv_moebius]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num : (1:ℝ)<(2:ℂ).re)
  have eft : LSeries f=ᶠ[𝓝 (2:ℂ)] (fun z=>(riemannZeta z)⁻¹) := by
    have high : ∀ᶠ z : ℂ in 𝓝 2,1<z.re := (Complex.continuous_re.continuousAt (x:=2)).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [high] with z hz
    have h:=ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hz
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz] at h
    rw [←one_div,eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hz),mul_comm];exact h
  have zn : riemannZeta 2≠0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have g := (differentiableAt_riemannZeta (s:=2) (by norm_num)).hasDerivAt.inv zn
  have val : LSeries (LSeries.logMul f) 2=deriv riemannZeta 2/(riemannZeta 2)^2 := by
    have d:=eft.deriv_eq
    change deriv (LSeries f) 2=deriv riemannZeta⁻¹ 2 at d
    rw [LSeries_deriv ab,g.deriv] at d
    linear_combination -d
  have hs := (LSeriesSummable_logMul_of_lt_re ab).LSeriesHasSum
  rw [val] at hs
  have re := RCLike.hasSum_re ℂ hs
  convert re using 1
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn]
    have eq : (LSeries.logMul f n)/(n:ℂ)^(2:ℂ)=
      (((ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2*log n : ℝ):ℂ) := by
      simp only [LSeries.logMul,f,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_intCast,
        Complex.ofReal_natCast,Complex.ofReal_log (Nat.cast_nonneg n),Complex.cpow_ofNat]
      ring
    change _=((LSeries.logMul f n)/(n:ℂ)^(2:ℂ)).re
    rw [eq,Complex.ofReal_re]

end YoungWu
end

-- QuadraticCoefficient
section
open Real Finset
namespace YoungWu
open private reconstruct from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

set_option maxHeartbeats 2200000 in

theorem hurwitz_ray_quadratic_term (u c z : ℝ) :
    hurwitzRayCoeff u 1 c z 2=2*z^2-2*z*(u+2*hurwitzStieltjes 0)+
      (hurwitzStieltjes 0)^2-2*hurwitzStieltjes 1+2*u*hurwitzStieltjes 0+(u^2+c^2)/2 := by
  simp [hurwitzRayCoeff,reconstruct,hurwitzRayHyperbolicPolynomial,hurwitzRayRowCoeff,
    hurwitzSquareValue,hurwitzLogMomentAt,hurwitzRayHyperbolicLeading,Fin.sum_univ_succ]
  ring

private theorem deriv_real_on_real {f : ℂ→ℂ} {a : ℝ} (h : DifferentiableAt ℂ f (a:ℂ))
    (v : ∀ y : ℝ,((f (y:ℂ)).re:ℂ)=f (y:ℂ)) : (deriv f (a:ℂ)).im=0 := by
  have m:=h.hasDerivAt.comp_ofReal
  have n:=h.hasDerivAt.real_of_complex.ofReal_comp
  have n' : HasDerivAt (fun y:ℝ=>f (y:ℂ)) (((deriv f (a:ℂ)).re:ℝ):ℂ) a := by
    convert n using 1;exact (funext v).symm
  have d := n'.unique m
  simpa only [Complex.ofReal_im] using (congrArg Complex.im d).symm

theorem hurwitz_radial_constant_im (κ : ℕ) : (hurwitzRadialConstant κ).im=0 := by
  have v (y : ℝ) : (((hurwitzSecondNumerator κ 1 (y:ℂ)).re):ℂ)=hurwitzSecondNumerator κ 1 (y:ℂ) := by
    rw [←Complex.conj_eq_iff_re]
    simp only [hurwitzSecondNumerator,Complex.ofReal_one,Complex.one_cpow,mul_one,map_mul,map_div₀,map_pow,
      ←Complex.exp_conj,←Complex.Gammaℝ_conj,map_add,map_one,map_ofNat,map_natCast,Complex.conj_ofReal]
  have d:=deriv_real_on_real (a:=0) (f:=hurwitzSecondNumerator κ 1)
    (hurwitzSecondNumerator_analytic (by norm_num) (by norm_num)).differentiableAt v
  simpa [hurwitzRadialConstant,Complex.mul_im] using d

end YoungWu
end

-- QuadraticClosedForm
section
open Real Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_moebius_squared_log_density :
    HasSum (fun n : ℕ=>(ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2*(log n)^2)
      (2*(deriv riemannZeta 2)^2/(riemannZeta 2)^3-
        deriv (deriv riemannZeta) 2/(riemannZeta 2)^2).re := by
  let f (n : ℕ) : ℂ := ArithmeticFunction.moebius n
  have ab : LSeries.abscissaOfAbsConv f<(2:ℂ).re := by
    rw [show LSeries.abscissaOfAbsConv f=1 from ArithmeticFunction.abscissaOfAbsConv_moebius]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num : (1:ℝ)<(2:ℂ).re)
  have high : ∀ᶠ z : ℂ in 𝓝 2,1<z.re := (Complex.continuous_re.continuousAt (x:=2)).eventually (lt_mem_nhds (by norm_num))
  have first : deriv (LSeries f)=ᶠ[𝓝 (2:ℂ)] (fun z => -(deriv riemannZeta z)/(riemannZeta z)^2) := by
    have e : LSeries f=ᶠ[𝓝 (2:ℂ)] (fun z=>(riemannZeta z)⁻¹) := by
      filter_upwards [high] with z hz
      have h:=ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hz
      rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz] at h
      rw [←one_div,eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hz),mul_comm];exact h
    filter_upwards [e.deriv,high] with z az hz
    have ne : z≠1 := fun eq=>by subst z;norm_num at hz
    exact az.trans (((differentiableAt_riemannZeta ne).hasDerivAt.inv (riemannZeta_ne_zero_of_one_lt_re hz)).deriv)
  have az : AnalyticAt ℂ riemannZeta 2 :=
    differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds (by norm_num : (2:ℂ)≠1))
  have zn := riemannZeta_ne_zero_of_one_lt_re (s:=2) (by norm_num)
  have g := (az.deriv.differentiableAt.hasDerivAt.neg).div (az.differentiableAt.hasDerivAt.pow 2) (pow_ne_zero _ zn)
  have v := LSeries_iteratedDeriv 2 ab
  simp only [iteratedDeriv_succ,Function.iterate_succ_apply',Function.iterate_zero_apply,neg_one_sq,one_mul] at v
  have v' : LSeries (LSeries.logMul (LSeries.logMul f)) 2=
      2*(deriv riemannZeta 2)^2/(riemannZeta 2)^3-deriv (deriv riemannZeta) 2/(riemannZeta 2)^2 := by
    change deriv (deriv (LSeries f)) 2=LSeries (LSeries.logMul (LSeries.logMul f)) 2 at v
    rw [←v,first.deriv_eq]
    apply g.deriv.trans
    simp only [Pi.pow_apply,Pi.neg_apply]
    field_simp [zn];ring
  have hs := (LSeriesSummable_logMul_of_lt_re (by simpa only [LSeries.abscissaOfAbsConv_logMul] using ab :
    LSeries.abscissaOfAbsConv (LSeries.logMul f)<(2:ℂ).re)).LSeriesHasSum
  rw [v'] at hs
  have h := RCLike.hasSum_re ℂ hs
  convert h using 1
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn]
    have e : (LSeries.logMul (LSeries.logMul f) n)/(n:ℂ)^(2:ℂ)=
        (((ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2*(log n)^2:ℝ):ℂ) := by
      simp only [LSeries.logMul,f,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_intCast,
        Complex.ofReal_natCast,Complex.ofReal_log (Nat.cast_nonneg n),Complex.cpow_ofNat]
      ring
    change _=((LSeries.logMul (LSeries.logMul f) n)/(n:ℂ)^(2:ℂ)).re
    rw [e,Complex.ofReal_re]

private theorem parity_two (κ : ℕ) :
    let u:=(hurwitzRadialConstant κ).re
    let γ:=Real.eulerMascheroniConstant
    let S₁:=(deriv riemannZeta 2/(riemannZeta 2)^2).re
    let S₂:=(2*(deriv riemannZeta 2)^2/(riemannZeta 2)^3-deriv (deriv riemannZeta) 2/(riemannZeta 2)^2).re
    hurwitzParityModelCoeffs κ 2=2*S₂-2*(u+2*γ)*S₁+(6/π^2)*(γ^2-2*hurwitzStieltjes 1+2*u*γ+u^2/2) := by
  intro u γ S₁ S₂
  let f (n : ℕ) := (ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2
  let g (n : ℕ) := f n*log n
  let h (n : ℕ) := f n*(log n)^2
  let a := γ^2-2*hurwitzStieltjes 1+2*u*γ+u^2/2
  let b := 2*(u+2*γ)
  have hs : HasSum h S₂:=hurwitz_moebius_squared_log_density
  have gs : HasSum g S₁:=hurwitz_moebius_log_density
  have fs : HasSum f (6/π^2):=hurwitz_moebius_density
  let F (n : ℕ) := 2*h n-b*g n+f n*a
  have M : HasSum F _ := ((hs.mul_left 2).sub (gs.mul_left b)).add (fs.mul_right a)
  have h0 : F 0=0 := by simp [F,h,g,f]
  have t:=M.summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,h0,zero_add,M.tsum_eq] at t
  apply Eq.trans _ t
  apply tsum_congr;intro n
  dsimp only [hurwitzParityModelCoeffs,hurwitzRayMean,hurwitzRayCoeffTerm,F,g,h,f,a,b,u,γ]
  rw [hurwitz_ray_quadratic_term,hurwitz_radial_constant_im,hurwitz_stieltjes_zero_eq]
  ring

end YoungWu
end

-- WuSixResidue
section
namespace YoungWu

structure HurwitzWuRow where
  w : ℂ
  swappedCubes : ℂ
  d : ℂ
  squares : ℂ
  cubes : ℂ
  fourths : ℂ

noncomputable def hurwitzWuRows (f : HurwitzWuRow→ℂ) : ℂ :=
  f ⟨0,0,6,38,126,434⟩/72 - f ⟨2,8,2,22,58,274⟩/8 + f ⟨3,27,0,20,0,164⟩/9 +
  f ⟨3,9,0,20,0,164⟩/9 - f ⟨4,28,-2,22,-58,274⟩/8 + f ⟨6,36,-6,38,-126,434⟩/72

structure HurwitzWuLogJet where
  v : ℂ
  b : ℂ
  c : ℂ
  e : ℂ
  f : ℂ
  g : ℂ
  h : ℂ
  j : ℂ

noncomputable def hurwitzWuClosedQuartic (q : HurwitzWuLogJet) (y : ℂ) :=
  let Y := y+2*q.v
  let B := q.b+2*q.c
  Y^4/12+2*B*Y^2+(-4*q.e+16*q.f+q.g)*Y+4*B^2-20*q.h+32*q.j

end YoungWu
end

-- WuTaylorJet
section
open Finset Filter Asymptotics
open scoped Topology
namespace YoungWu

noncomputable def hurwitzWuTaylorCoefficient (f : ℂ→ℂ) (n : ℕ) :=
  iteratedDeriv n f 0/(n.factorial:ℂ)

noncomputable def hurwitzWuTaylor (a b c d z : ℂ) := a*z+b*z^2+c*z^3+d*z^4

def HurwitzWuTaylorJet (f : ℂ→ℂ) (a b c d : ℂ) : Prop :=
  (fun z=>f z-hurwitzWuTaylor a b c d z)=O[𝓝 0] (fun z : ℂ=>z^5)

theorem HurwitzWuTaylorJet.add {f g : ℂ→ℂ} {a b c d A B C D : ℂ}
    (u : HurwitzWuTaylorJet f a b c d) (v : HurwitzWuTaylorJet g A B C D) :
    HurwitzWuTaylorJet (fun z=>f z+g z) (a+A) (b+B) (c+C) (d+D) := by
  apply (IsBigO.add u v).congr (fun z=>?_) (fun _=>rfl)
  dsimp [hurwitzWuTaylor];ring

theorem HurwitzWuTaylorJet.neg {f : ℂ→ℂ} {a b c d : ℂ} (u : HurwitzWuTaylorJet f a b c d) :
    HurwitzWuTaylorJet (fun z=> -(f z)) (-a) (-b) (-c) (-d) := by
  apply u.neg_left.congr (fun z=>?_) (fun _=>rfl)
  dsimp [hurwitzWuTaylor];ring

theorem HurwitzWuTaylorJet.sub {f g : ℂ→ℂ} {a b c d A B C D : ℂ}
    (u : HurwitzWuTaylorJet f a b c d) (v : HurwitzWuTaylorJet g A B C D) :
    HurwitzWuTaylorJet (fun z=>f z-g z) (a-A) (b-B) (c-C) (d-D) := by
  simpa only [sub_eq_add_neg] using u.add v.neg

theorem HurwitzWuTaylorJet.scale {f : ℂ→ℂ} {a b c d : ℂ}
    (u : HurwitzWuTaylorJet f a b c d) (k : ℂ) :
    HurwitzWuTaylorJet (fun z=>f (k*z)) (k*a) (k^2*b) (k^3*c) (k^4*d) := by
  have ht : Tendsto (fun z : ℂ=>k*z) (𝓝 0) (𝓝 0) := by simpa using (tendsto_const_nhds (x:=k)).mul (tendsto_id (α:=ℂ) (x:=𝓝 0))
  have o := u.comp_tendsto ht
  have m : (fun z : ℂ=>(k*z)^5)=O[𝓝 0] (fun z : ℂ=>z^5) := by
    simpa only [mul_pow] using (isBigO_refl (fun z : ℂ=>z^5) (𝓝 0)).const_mul_left (k^5)
  apply (o.trans m).congr (fun z=>?_) (fun _=>rfl)
  dsimp [hurwitzWuTaylor];ring

end YoungWu
end

-- WuShiftedRows
section
open Finset Asymptotics Filter
open scoped Topology
namespace YoungWu

structure HurwitzWuFour where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

noncomputable def hurwitzWuPowerSum (u : HurwitzWuFour) (n : ℕ) := u.a^n+u.b^n+u.c^n+u.d^n
noncomputable def hurwitzWuPhysicalRows (F : HurwitzWuFour→HurwitzWuFour→ℂ) :=
  F ⟨2,3,3,4⟩ ⟨0,0,0,0⟩/72 -
  F ⟨4,1,1,-2⟩ ⟨0,2,0,0⟩/8 +
  F ⟨3,1,-1,-3⟩ ⟨0,3,0,0⟩/9 +
  F ⟨3,-1,1,-3⟩ ⟨1,2,0,0⟩/9 -
  F ⟨2,-1,-1,-4⟩ ⟨1,3,0,0⟩/8 +
  F ⟨-2,-3,-3,-4⟩ ⟨0,1,2,3⟩/72

noncomputable def hurwitzWuRowOf (u s : HurwitzWuFour) : HurwitzWuRow where
  w := hurwitzWuPowerSum s 1
  swappedCubes := hurwitzWuPowerSum s 3
  d := hurwitzWuPowerSum u 1/2
  squares := hurwitzWuPowerSum u 2
  cubes := hurwitzWuPowerSum u 3
  fourths := hurwitzWuPowerSum u 4

noncomputable def hurwitzWuSourceJet (P E G : ℂ→ℂ) : HurwitzWuLogJet where
  v := 2*hurwitzWuTaylorCoefficient P 1-hurwitzWuTaylorCoefficient E 1
  b := hurwitzWuTaylorCoefficient P 2
  c := -hurwitzWuTaylorCoefficient E 2
  e := hurwitzWuTaylorCoefficient P 3
  f := -hurwitzWuTaylorCoefficient E 3
  g := -2*hurwitzWuTaylorCoefficient G 3
  h := hurwitzWuTaylorCoefficient P 4
  j := -hurwitzWuTaylorCoefficient E 4

end YoungWu
end

-- WuAnalyticFactors
section
open Filter Complex
open scoped Topology
namespace YoungWu


noncomputable def hurwitzWuPoleLog (z : ℂ) := Complex.log (riemannZeta₁ (1+z))
noncomputable def hurwitzWuEulerLog (z : ℂ) := Complex.log (riemannZeta (2+z)/riemannZeta 2)
noncomputable def hurwitzWuGammaLog (κ : ℕ) (z : ℂ) :=
  Complex.log (Gammaℝ (1/2+(κ:ℂ)+z)/Gammaℝ (1/2+(κ:ℂ)))

private noncomputable def normLog (f : ℂ→ℂ) (a z : ℂ) := Complex.log (f (a+z)/f a)

private theorem log_data (f : ℂ→ℂ) (a : ℂ) (ha : AnalyticAt ℂ f a) (nz : f a≠0) :
    AnalyticAt ℂ (normLog f a) 0 ∧ normLog f a 0=0 ∧
    (∀ᶠ z in 𝓝 (0:ℂ),Complex.exp (normLog f a z)=f (a+z)/f a) ∧
    deriv (normLog f a) 0=deriv f a/f a ∧
    deriv (deriv (normLog f a)) 0=deriv (deriv f) a/f a-(deriv f a/f a)^2 := by
  let tr (z : ℂ) := a+z
  have ta : AnalyticAt ℂ tr 0 := by dsimp [tr];fun_prop
  have te : tr 0=a := add_zero _
  let F (z : ℂ) := f (tr z)/f a
  have af : AnalyticAt ℂ F 0 := ((te.symm ▸ ha).comp ta).div analyticAt_const nz
  have f1 : F 0=1 := by simp [F,tr,nz]
  have slit : F 0∈Complex.slitPlane := f1 ▸ Complex.one_mem_slitPlane
  have es := af.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds slit)
  have ef : ∀ᶠ z in 𝓝 (0:ℂ),AnalyticAt ℂ f (tr z) := by
    apply Filter.Tendsto.eventually _ ha.eventually_analyticAt
    simpa only [te] using ta.continuousAt.tendsto
  have df (z : ℂ) (az : AnalyticAt ℂ f (tr z)) :
      HasDerivAt (fun w => f (tr w)) (deriv f (tr z)) z := by
    simpa only [Function.comp_def,mul_one,tr] using az.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_add a)
  have loc : deriv (normLog f a)=ᶠ[𝓝 (0:ℂ)] (fun z => deriv f (tr z)/f (tr z)) := by
    filter_upwards [es,ef] with z h s
    apply (((df z s).div_const (f a)).clog h).deriv.trans
    field_simp [nz]
  have fdr : HasDerivAt (fun z => deriv f (tr z)) (deriv (deriv f) a) 0 := by
    simpa only [Function.comp_def,mul_one,add_zero,tr] using
      ha.deriv.differentiableAt.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℂ)).const_add a) (add_zero a).symm
  have fda : HasDerivAt (fun z => f (tr z)) (deriv f a) 0 := by simpa only [te] using df 0 (te.symm ▸ ha)
  refine ⟨af.clog slit,by simp [normLog,nz],es.mono (fun z hz => Complex.exp_log (Complex.slitPlane_ne_zero hz)),?_,?_⟩
  · exact loc.eq_of_nhds.trans (by rw [te])
  · rw [loc.deriv_eq]
    apply (fdr.div fda (te.symm ▸ nz)).deriv.trans
    simp only [te];field_simp [nz]

private theorem pole_eq : hurwitzWuPoleLog=normLog riemannZeta₁ 1 := by
  funext z;simp [hurwitzWuPoleLog,normLog,riemannZeta₁_one]

private theorem pole_second : deriv (deriv riemannZeta₁) 1=2*deriv riemannZeta₀ 1 := by
  have d (z : ℂ) : deriv riemannZeta₁ z=riemannZeta₀ z+(z-1)*deriv riemannZeta₀ z := by
    have h := (((hasDerivAt_id' z).sub_const 1).mul (differentiable_riemannZeta₀ z).hasDerivAt).const_add 1
    apply h.deriv.trans; simp
  have de : deriv riemannZeta₁=(fun z => riemannZeta₀ z+(z-1)*deriv riemannZeta₀ z) := funext d
  rw [de]
  have h := (differentiable_riemannZeta₀ 1).hasDerivAt.add (((hasDerivAt_id' (1:ℂ)).sub_const 1).mul
    (differentiable_riemannZeta₀.analyticAt (1:ℂ)).deriv.differentiableAt.hasDerivAt)
  apply h.deriv.trans
  simp;ring

theorem hurwitz_wu_pole_log_data :
    AnalyticAt ℂ hurwitzWuPoleLog 0 ∧ hurwitzWuPoleLog 0=0 ∧
    (∀ᶠ z in 𝓝 (0:ℂ),Complex.exp (hurwitzWuPoleLog z)=riemannZeta₁ (1+z)) ∧
    deriv hurwitzWuPoleLog 0=(Real.eulerMascheroniConstant:ℂ) ∧
    deriv (deriv hurwitzWuPoleLog) 0=2*deriv riemannZeta₀ 1-(Real.eulerMascheroniConstant:ℂ)^2 := by
  simpa only [pole_eq,riemannZeta₁_one,deriv_riemannZeta₁_one,div_one,pole_second] using
    log_data riemannZeta₁ 1 (differentiable_riemannZeta₁.analyticAt 1) (by rw [riemannZeta₁_one];norm_num)

theorem hurwitz_wu_euler_log_data :
    AnalyticAt ℂ hurwitzWuEulerLog 0 ∧ hurwitzWuEulerLog 0=0 ∧
    (∀ᶠ z in 𝓝 (0:ℂ),Complex.exp (hurwitzWuEulerLog z)=riemannZeta (2+z)/riemannZeta 2) ∧
    deriv hurwitzWuEulerLog 0=deriv riemannZeta 2/riemannZeta 2 ∧
    deriv (deriv hurwitzWuEulerLog) 0=deriv (deriv riemannZeta) 2/riemannZeta 2-(deriv riemannZeta 2/riemannZeta 2)^2 := by
  exact log_data riemannZeta 2 (differentiableOn_riemannZeta.analyticAt
    (isOpen_compl_singleton.mem_nhds (by norm_num : (2:ℂ)≠1))) (riemannZeta_ne_zero_of_one_lt_re (by norm_num))

theorem hurwitz_wu_gamma_log_data (κ : ℕ) :
    let a:=(1/2:ℂ)+κ
    AnalyticAt ℂ (hurwitzWuGammaLog κ) 0 ∧ hurwitzWuGammaLog κ 0=0 ∧
    (∀ᶠ z in 𝓝 (0:ℂ),Complex.exp (hurwitzWuGammaLog κ z)=Gammaℝ (a+z)/Gammaℝ a) ∧
    2*deriv (hurwitzWuGammaLog κ) 0=Complex.digamma (a/2)-Complex.log (Real.pi:ℂ) := by
  intro a
  have ap : 0<a.re := by dsimp [a];simp;linarith [Nat.cast_nonneg (α:=ℝ) κ]
  have nz:=Gammaℝ_ne_zero_of_re_pos ap
  have ha : AnalyticAt ℂ Gammaℝ a := by
    simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv.analyticAt a).inv (inv_ne_zero nz)
  obtain ⟨an,z,e,d,_⟩:=log_data Gammaℝ a ha nz
  refine ⟨an,z,e,?_⟩
  change 2*deriv (normLog Gammaℝ a) 0=_
  rw [d]
  exact gamma_log a ap

end YoungWu
end

-- WuUnramifiedMain
section
open Complex Finset Filter
open scoped Topology
namespace YoungWu

noncomputable def HurwitzWuFour.coords (u : HurwitzWuFour) : Fin 4→ℂ := ![u.a,u.b,u.c,u.d]
noncomputable def HurwitzWuFour.product (u : HurwitzWuFour) := u.a*u.b*u.c*u.d

noncomputable def hurwitzWuUnramifiedRow (κ : ℕ) (x : ℂ) (u s : HurwitzWuFour) (z : ℂ) :=
  let a:=(1/2:ℂ)+κ
  ((∏ i,riemannZeta (1+u.coords i*z))/riemannZeta (2+(hurwitzWuRowOf u s).d*z))*
    (∏ j,Gammaℝ (a-s.coords j*z)/Gammaℝ (a+s.coords j*z))*Complex.exp (-((hurwitzWuRowOf u s).w*x*z))

noncomputable def hurwitzWuParityMain (κ : ℕ) (x : ℂ) :=
  hurwitzWuClosedQuartic (hurwitzWuSourceJet hurwitzWuPoleLog hurwitzWuEulerLog (hurwitzWuGammaLog κ))
    (x+2*hurwitzWuTaylorCoefficient (hurwitzWuGammaLog κ) 1)/riemannZeta 2

end YoungWu
end

-- WuPrimeMainError
section
open Complex Metric Asymptotics Filter
open scoped Topology
namespace YoungWu

private theorem physical_bound (F : HurwitzWuFour→HurwitzWuFour→ℂ) (K : HurwitzWuFour→HurwitzWuFour→ℝ)
    {T:ℝ} (h : ∀u s, ‖F u s‖≤K u s*T) :
    ‖hurwitzWuPhysicalRows F‖≤(K ⟨2,3,3,4⟩ ⟨0,0,0,0⟩/72 + K ⟨4,1,1,-2⟩ ⟨0,2,0,0⟩/8 +
    K ⟨3,1,-1,-3⟩ ⟨0,3,0,0⟩/9 + K ⟨3,-1,1,-3⟩ ⟨1,2,0,0⟩/9 + K ⟨2,-1,-1,-4⟩ ⟨1,3,0,0⟩/8 +
    K ⟨-2,-3,-3,-4⟩ ⟨0,1,2,3⟩/72)*T := by
  unfold hurwitzWuPhysicalRows
  grw [norm_add_le,norm_sub_le,norm_add_le,norm_add_le,norm_sub_le]
  simp only [norm_div,Complex.norm_ofNat]
  grw [h,h,h,h,h,h]
  apply le_of_eq;ring

end YoungWu
end

-- ExplicitArithmeticMoments
section
open Finset Real Filter
open scoped Topology
namespace YoungWu
open private ray_coeff_delta from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part021RayMean
open private reconstruct from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

theorem hurwitz_ray_mass_linear_value :
    hurwitzRayMassLinear=2*Real.eulerMascheroniConstant*(6/π^2)-
      2*(deriv riemannZeta 2/(riemannZeta 2)^2).re := by
  let f (n : ℕ) := (ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2
  let g (n : ℕ) := f n*log n
  let γ:=Real.eulerMascheroniConstant
  have hf : HasSum f (6/π^2) := hurwitz_moebius_density
  have hg : HasSum g (deriv riemannZeta 2/(riemannZeta 2)^2).re := hurwitz_moebius_log_density
  have h := (((hf.mul_left (2*γ)).sub (hg.mul_left 2)).mul_left (2/7:ℝ))
  let F (n : ℕ) := (2/7:ℝ)*((2*γ)*f n-2*g n)
  have M : HasSum F _ := h
  have h0 : F 0=0 := by simp [F,f,g]
  have t:=M.summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,h0,zero_add,M.tsum_eq] at t
  unfold hurwitzRayMassLinear hurwitzRayMean
  rw [←(hurwitz_ray_coeff_summable 0 (2/7) 1 1).tsum_sub (hurwitz_ray_coeff_summable 0 (2/7) 0 1)]
  have equal (n : ℕ) : hurwitzRayCoeffTerm 0 (2/7) 1 1 n-hurwitzRayCoeffTerm 0 (2/7) 0 1 n=F (n+1) := by
    dsimp only [hurwitzRayCoeffTerm,F,g,f,γ]
    rw [←mul_sub,ray_coeff_delta]
    simp [hurwitz_stieltjes_zero_eq];ring
  simp_rw [equal]
  rw [t];ring

noncomputable def hurwitzLocalLaurentCoefficients (u c : ℝ) : Fin 5→ℝ :=
  let a:=hurwitzStieltjes 0
  let b:=hurwitzStieltjes 1
  let e:=hurwitzStieltjes 2
  let f:=hurwitzStieltjes 3
  let w:=a^2-2*b
  let t:=e-2*a*b
  let v:=b^2+a*e-f/3
  let U:=u^2+c^2
  ![U*w+2*u*t+2*v, 2*a*U+2*u*w+2*t, U/2+2*a*u+w, (u+2*a)/3, 1/12]

set_option maxHeartbeats 1600000 in

theorem hurwitz_local_affine_coefficients (u c z : ℝ) :
    let P:=hurwitzLocalLaurentCoefficients u c
    let a:=-2*z
    hurwitzRayCoeff u 1 c z 1=P 1+2*a*P 2+3*a^2*P 3+4*a^3*P 4 ∧
    hurwitzRayCoeff u 1 c z 0=P 0+a*P 1+a^2*P 2+a^3*P 3+a^4*P 4 := by
  simp [hurwitzLocalLaurentCoefficients,hurwitzRayCoeff,reconstruct,hurwitzRayHyperbolicPolynomial,hurwitzRayRowCoeff,
    hurwitzSquareValue,hurwitzLogMomentAt,hurwitzRayHyperbolicLeading,Fin.sum_univ_succ]
  constructor <;> ring

end YoungWu
end

-- StieltjesMellin
section
open Real Finset Filter MeasureTheory Set Asymptotics
open scoped Topology
namespace YoungWu

private theorem mellin_log_square {t : ℝ} (tp : 0<t) :
    IntegrableOn (fun x : ℝ => (log x)^2*x^(-(t+1))) (Ioi 1) ∧
    (∫ x in Ioi (1:ℝ),(log x)^2*x^(-(t+1)))=2/t^3 := by
  let f (x : ℝ) := -((log x)^2/t+2*log x/t^2+2/t^3)*x^(-t)
  have h (x : ℝ) (hx : x∈Ici (1:ℝ)) :
      HasDerivAt f ((log x)^2*x^(-(t+1))) x := by
    have xp:=zero_lt_one.trans_le (show 1≤x from hx)
    have a:=Real.hasDerivAt_log xp.ne'
    have b:=Real.hasDerivAt_rpow_const (p := -t) (Or.inl xp.ne')
    apply (((((a.pow 2).div_const t).add ((a.const_mul 2).div_const (t^2))).add_const (2/t^3)).neg.mul b).congr_deriv
    rw [show -t-1= -(t+1) by ring,show x^(-t)=x^(-(t+1))*x by rw [←rpow_add_one xp.ne'];ring_nf]
    simp only [Pi.pow_apply,Pi.neg_apply,Pi.add_apply]
    field_simp [tp.ne',xp.ne'];ring
  have lim (n : ℕ) : Tendsto (fun x : ℝ => (log x)^n*x^(-t)) atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_rpow_atTop (n:ℝ) tp).tendsto_div_nhds_zero).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [rpow_natCast,rpow_neg hx,div_eq_mul_inv]
  have l : Tendsto f atTop (𝓝 0) := by
    have t2 := (lim 2).div_const t
    have t1 := ((lim 1).const_mul 2).div_const (t^2)
    have t0 := (lim 0).const_mul (2/t^3)
    have e : Tendsto (fun x : ℝ => -(((log x)^2*x^(-t)/t+2*((log x)^1*x^(-t))/t^2)+2/t^3*((log x)^0*x^(-t)))) atTop (𝓝 0) := by simpa using ((t2.add t1).add t0).neg
    exact e.congr' (Filter.Eventually.of_forall (fun x => by dsimp [f];ring))
  have hI := integrableOn_Ioi_deriv_of_nonneg' h (fun x hx => mul_nonneg (sq_nonneg _) (rpow_nonneg (zero_le_one.trans hx.le) _)) l
  refine ⟨hI,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' h hI l];simp [f]

private noncomputable def firstCoefficient (n : ℕ) := log (n:ℝ)/(n:ℝ)

private theorem shifted_zeta_prime {t : ℝ} (tp : 0<t) :
    LSeries (fun n : ℕ => (firstCoefficient n:ℂ)) (t:ℂ)= -deriv riemannZeta (1+(t:ℂ)) := by
  let s:=1+(t:ℂ)
  have sp : 1<s.re := by simp [s,tp]
  have ab : LSeries.abscissaOfAbsConv 1<s.re := by rw [LSeries.abscissaOfAbsConv_one];exact_mod_cast sp
  have eq : LSeries 1=ᶠ[𝓝 s] riemannZeta := (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds sp)).mono
    (fun z h => LSeries_one_eq_riemannZeta h)
  have e := eq.deriv_eq
  rw [LSeries_deriv ab] at e
  change _= -deriv riemannZeta s
  rw [←e,neg_neg]
  unfold LSeries
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · simp [hn]
  have cn : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
  simp only [LSeries.term_of_ne_zero hn,firstCoefficient,LSeries.logMul,Pi.one_apply,mul_one,Complex.ofReal_div,
    Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast,s,Complex.cpow_add _ _ cn,Complex.cpow_one]
  ring

private theorem harmonic_growth {r : ℝ} (rp : 0<r) :
    (fun n : ℕ => ∑ k∈Finset.Icc 1 n,firstCoefficient k) =O[atTop] fun n => (n:ℝ)^r := by
  obtain ⟨D,d0,H⟩ := hurwitz_log_error_bounds
  let c := |hurwitzStieltjes 1|+D
  let b := 2/r
  apply IsBigO.of_bound (b^2/2+c*(1+b))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have np:=zero_lt_one.trans_le n1
  let R := (n:ℝ)^(r/2)
  have R1 : 1≤R := one_le_rpow n1 (half_pos rp).le
  have re : R^2=(n:ℝ)^r := by dsimp [R];rw [←rpow_mul_natCast np.le];congr 1;push_cast;ring
  have lg : log (n:ℝ)≤b*R := (log_le_rpow_div np.le (half_pos rp)).trans_eq (by dsimp only [b,R];ring)
  have ly:=log_nonneg n1
  have hh := (H 1 (by decide)).1 (n:ℝ) n1
  simp only [hurwitzUpperLogError,Nat.floor_natCast,hurwitzLogPrimitive,Nat.cast_one,one_add_one_eq_two,
    hurwitzLogEnvelope,pow_one] at hh
  have pos (k : ℕ) (hk : k∈Finset.Icc 1 n) : 0≤firstCoefficient k := by
    dsimp [firstCoefficient];exact div_nonneg (log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hk).1)) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg (sum_nonneg pos),Real.norm_of_nonneg (rpow_nonneg np.le _),←re]
  have he : hurwitzLogHarmonic 1 n=∑ k∈Finset.Icc 1 n,firstCoefficient k := by simp [hurwitzLogHarmonic,hurwitzLogTerm,firstCoefficient]
  rw [he] at hh
  have aa:=le_abs_self (hurwitzStieltjes 1)
  have hsq:=pow_le_pow_left₀ ly lg 2
  have err := mul_le_mul_of_nonneg_left (div_le_self (by linarith : 0≤1+log (n:ℝ)) n1) d0
  have bb : 0≤b := by dsimp [b];positivity
  have zz : R≤R^2 := by nlinarith
  have lg2 := (mul_le_mul_of_nonneg_left zz bb)
  have Dp := mul_le_mul_of_nonneg_left (lg.trans lg2) d0
  have rquad : 1≤R^2 := one_le_pow₀ R1
  have cpos := abs_nonneg (hurwitzStieltjes 1)
  have hh' := (le_abs_self _).trans hh
  dsimp only [c]
  nlinarith only [hh',err,hsq,Dp,aa,mul_le_mul_of_nonneg_left rquad cpos,mul_le_mul_of_nonneg_left rquad d0,
    mul_nonneg (mul_nonneg cpos bb) (sq_nonneg R)]

private theorem integral_prime {t : ℝ} (tp : 0<t) :
    -deriv riemannZeta (1+(t:ℂ))=
    ((t*∫ x in Ioi (1:ℝ),hurwitzLogHarmonic 1 ⌊x⌋₊*x^(-(t+1)):ℝ):ℂ) := by
  rw [←shifted_zeta_prime tp,LSeries_eq_mul_integral_of_nonneg firstCoefficient (r:=t/2) (half_pos tp).le
     (by simpa using half_lt_self tp) (harmonic_growth (half_pos tp)) (fun n => by
       by_cases e:n=0
       · simp [firstCoefficient,e]
       · dsimp [firstCoefficient];exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e)) (Nat.cast_nonneg _)),
     Complex.ofReal_mul,←integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x (hx : 1<x)
  have xp := zero_lt_one.trans hx
  simp only [hurwitzLogHarmonic,hurwitzLogTerm,pow_one,Complex.ofReal_mul,Complex.ofReal_sum,firstCoefficient,
    Complex.ofReal_cpow xp.le,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_one]

private theorem regularized_bound :
    ∃ C : ℝ,0≤C ∧ ∀ {t : ℝ},0<t →
    ‖deriv riemannZeta₀ (1+(t:ℂ))+(hurwitzStieltjes 1:ℝ)‖≤C*t := by
  obtain ⟨D,dp,H⟩:=hurwitz_log_error_bounds
  let weight (x : ℝ) := 3*D*x^(-(3/2:ℝ))
  have wi : IntegrableOn weight (Ioi 1) := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ)< -1) zero_lt_one).const_mul _
  let C := ∫ x in Ioi (1:ℝ),weight x
  have pos : ∀ᵐ x ∂volume.restrict (Ioi (1:ℝ)),1<x := ae_restrict_mem measurableSet_Ioi
  have cp : 0≤C := integral_nonneg_of_ae (pos.mono (fun x hx => by dsimp [weight];positivity [zero_lt_one.trans hx]))
  refine ⟨C,cp,fun {t} tp => ?_⟩
  let W (x : ℝ) := x^(-(t+1))
  let E (x : ℝ) := hurwitzUpperLogError 1 x
  have em : Measurable E := by
    have a : Measurable (fun x : ℝ => hurwitzLogHarmonic 1 ⌊x⌋₊) := (measurable_of_countable (f:=hurwitzLogHarmonic 1)).comp Nat.measurable_floor
    have b : Measurable (hurwitzLogPrimitive 1) := by unfold hurwitzLogPrimitive;fun_prop
    exact (a.sub b).sub measurable_const
  have wm : Measurable W := by dsimp [W];fun_prop
  have eb (x : ℝ) (hx : 1<x) : ‖E x*W x‖≤weight x := by
    have xp:=zero_lt_one.trans hx
    have h := (H 1 (by decide)).1 x hx.le
    simp only [hurwitzLogEnvelope,pow_one] at h
    have w0 : 0≤W x := rpow_nonneg xp.le _
    have small : W x≤x^(-(1:ℝ)) := rpow_le_rpow_of_exponent_le hx.le (by linarith)
    have s1 := one_le_rpow hx.le (by norm_num : (0:ℝ)≤1/2)
    have lx := log_le_rpow_div xp.le (by norm_num : (0:ℝ)<1/2)
    have lt : 1+log x≤3*x^(1/2:ℝ) := by linarith
    change |E x*W x|≤_
    rw [abs_mul,abs_of_nonneg w0]
    apply (mul_le_mul h small w0 (mul_nonneg dp (div_nonneg (by linarith [log_nonneg hx.le]) xp.le))).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lt xp.le) dp) (rpow_nonneg xp.le _)).trans_eq
    dsimp [weight]
    rw [div_eq_mul_inv,←rpow_neg_one x]
    have pow : x^(1/2:ℝ)*x^(-(1:ℝ))*x^(-(1:ℝ))=x^(-(3/2:ℝ)) := by rw [←rpow_add xp,←rpow_add xp];norm_num
    linear_combination 3*D*pow
  have ei : IntegrableOn (fun x=>E x*W x) (Ioi 1) :=
    wi.mono' (em.mul wm).aestronglyMeasurable (pos.mono eb)
  have ib : |∫ x in Ioi (1:ℝ),E x*W x|≤C := (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono_ae ei.norm wi (pos.mono eb))
  have wI : IntegrableOn W (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith : -(t+1)< -1) zero_lt_one
  have wv : (∫ x in Ioi (1:ℝ),W x)=1/t := by rw [show W=fun x=>x^(-(t+1)) from rfl,integral_Ioi_rpow_of_lt (by linarith) zero_lt_one];simp
  obtain ⟨sqI,sqv⟩:=mellin_log_square tp
  let I := ∫ x in Ioi (1:ℝ),E x*W x
  have eq : (∫ x in Ioi (1:ℝ),hurwitzLogHarmonic 1 ⌊x⌋₊*W x)=
      1/t^3+hurwitzStieltjes 1/t+I := by
    have d (x : ℝ) : hurwitzLogHarmonic 1 ⌊x⌋₊*W x=
        (1/2)*((log x)^2*x^(-(t+1)))+hurwitzStieltjes 1*W x+E x*W x := by
      dsimp only [E,W,hurwitzUpperLogError,hurwitzLogPrimitive,Nat.cast_one,one_add_one_eq_two];ring
    simp_rw [d]
    have sumI : IntegrableOn (fun x => (1/2)*((log x)^2*x^(-(t+1)))+hurwitzStieltjes 1*W x) (Ioi 1) := (sqI.const_mul (1/2)).add (wI.const_mul (hurwitzStieltjes 1))
    rw [integral_add sumI ei,integral_add (sqI.const_mul (1/2)) (wI.const_mul (hurwitzStieltjes 1)),
        integral_const_mul,integral_const_mul,sqv,wv]
    dsimp only [I];ring
  have aa := integral_prime tp
  change -deriv riemannZeta (1+(t:ℂ))=((t*(∫ x in Ioi (1:ℝ),hurwitzLogHarmonic 1 ⌊x⌋₊*W x):ℝ):ℂ) at aa
  have sn : 1+(t:ℂ)≠1 := by intro e;have := congrArg Complex.re e;simp at this;linarith
  rw [eq,deriv_riemannZeta_eq_neg_inv_sub_sq_add sn] at aa
  have val : deriv riemannZeta₀ (1+(t:ℂ))+(hurwitzStieltjes 1:ℝ)= -((t*I:ℝ):ℂ) := by
    push_cast at aa ⊢
    have tn : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr tp.ne'
    rw [add_sub_cancel_left,show (t:ℂ)*(1/(t:ℂ)^3+(hurwitzStieltjes 1:ℝ)/(t:ℂ)+I)=((t:ℂ)⁻¹)^2+(hurwitzStieltjes 1:ℝ)+(t:ℂ)*I by field_simp [tn]] at aa
    linear_combination -aa
  rw [val,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos tp,mul_comm C t]
  exact mul_le_mul_of_nonneg_left ib tp.le

theorem hurwitz_stieltjes_one_derivative : deriv riemannZeta₀ 1= -(hurwitzStieltjes 1:ℝ) := by
  obtain ⟨C,_,b⟩:=regularized_bound
  have q : Tendsto (fun t : ℝ => deriv riemannZeta₀ (1+(t:ℂ))+(hurwitzStieltjes 1:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun t:ℝ=>C*t) _ (by simpa using (tendsto_id (x:=𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)) |>.const_mul C)
    filter_upwards [self_mem_nhdsWithin] with t ht using b ht
  have g : Tendsto (fun t:ℝ=>1+(t:ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)) |>.const_add 1
  have c:=((differentiable_riemannZeta₀.analyticAt (1:ℂ)).deriv.continuousAt.tendsto.comp g).add_const ((hurwitzStieltjes 1:ℝ):ℂ)
  exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique c q)

theorem hurwitz_wu_pole_log_quadratic :
    deriv (deriv hurwitzWuPoleLog) 0/2= -(hurwitzStieltjes 1:ℝ)-(Real.eulerMascheroniConstant:ℂ)^2/2 := by
  rw [hurwitz_wu_pole_log_data.2.2.2.2,hurwitz_stieltjes_one_derivative];ring

end YoungWu
end

-- FullDistinctFormula
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private ray_floor_two from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

noncomputable def hurwitzFullDistinct (p : ℕ) [Fact p.Prime] :=
  hurwitzRayBucket p (p^2) ((hurwitzRayPairs p (p^2)).filter fun z=>z.1≠z.2)

set_option maxHeartbeats 1400000 in
theorem hurwitz_central_distinct_formula :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],3 ≤ p →
    |centralMoment p-hurwitzNormalizedBucket p (hurwitzAllRayDiagonalMass p (p^2)+(hurwitzFullDistinct p).re-
      hurwitzRayPrincipalMass p (p^2))| ≤ C/(p:ℝ)^2 := by
  obtain ⟨C,c0,H⟩ := hurwitz_central_ray_approximation (by norm_num : 0<(1:ℝ))
  refine ⟨C,c0,fun p _ hp=>?_⟩
  let N := p^2
  let P := hurwitzRayPairs p N
  have diagonal := hurwitz_masked_ray_diagonal p N hp (fun _=>True)
  simp only [and_true,filter_true]  at diagonal
  have split := hurwitz_ray_bucket_partition p N P (fun z=>z.1=z.2)
  change hurwitzRayBucket p N (P.filter fun z=>z.1=z.2)=((hurwitzAllRayDiagonalMass p N:ℝ):ℂ) at diagonal
  have part : hurwitzRayBucket p N P=((hurwitzAllRayDiagonalMass p N:ℝ):ℂ)+hurwitzFullDistinct p := by
    apply split.symm.trans
    apply congrArg₂ (·+·)
    · apply Eq.trans _ diagonal;apply congrArg (hurwitzRayBucket p N);ext z;simp only [mem_filter]
    · unfold hurwitzFullDistinct;apply congrArg (hurwitzRayBucket p N);ext z;simp only [P,N,mem_filter]
  have e := hurwitz_centered_ray_energy p N
  rw [hurwitz_full_ray_bucket,show hurwitzUnitRays p N×ˢhurwitzUnitRays p N=P from rfl,part] at e
  have pr : hurwitzRayTotal p N*conj (hurwitzRayTotal p N)/((p-1:ℕ):ℂ)=((hurwitzRayPrincipalMass p N:ℝ):ℂ) := by
    simp only [hurwitzRayPrincipalMass,Complex.ofReal_div,Complex.ofReal_natCast,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [pr] at e
  have a := congrArg Complex.re e
  simp only [Complex.ofReal_re,Complex.sub_re,Complex.add_re] at a
  have h := H p hp
  dsimp only at h
  rw [ray_floor_two p] at h
  change (∑ x∈(univ:Finset (ZMod p)).erase 0,‖hurwitzRayFunction N x-hurwitzRayTotal p N/((p-1:ℕ):ℂ)‖^2)=
    hurwitzAllRayDiagonalMass p N+(hurwitzFullDistinct p).re-hurwitzRayPrincipalMass p N at a
  change |centralMoment p-((p-1:ℕ):ℝ)/(p-2:ℕ)*(∑ x∈(univ:Finset (ZMod p)).erase 0,‖hurwitzRayFunction N x-hurwitzRayTotal p N/((p-1:ℕ):ℂ)‖^2)| ≤ _ at h
  rw [a] at h
  exact h

end YoungWu
end

-- BoxGcdAverage
section
open Finset Real
open scoped Classical
namespace YoungWu

open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

theorem hurwitz_box_gcd_average (A B : ℕ) (S : Finset (ℕ×ℕ))
    (sub : S⊆Icc 1 A ×ˢ Icc 1 B) :
    (∑ x∈S,(Nat.gcd x.1 x.2:ℝ))≤(A:ℝ)*B*(1+log (min A B:ℕ)) := by
  let g (x : ℕ×ℕ) := Nat.gcd x.1 x.2
  let I := Icc 1 (min A B)
  have props (x : ℕ×ℕ) (hx : x∈S) : (1≤x.1 ∧ x.1≤A) ∧ (1≤x.2 ∧ x.2≤B) := by
    obtain ⟨a,b⟩ := mem_product.mp (sub hx)
    exact ⟨mem_Icc.mp a,mem_Icc.mp b⟩
  have into (x : ℕ×ℕ) (hx : x∈S) : g x∈I := by
    obtain ⟨a,b⟩ := props x hx
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ a.1,le_min ((Nat.gcd_le_left _ a.1).trans a.2)
      ((Nat.gcd_le_right _ b.1).trans b.2)⟩
  have one (d : ℕ) (hd : d∈I) : (∑ x∈S.filter (fun x=>g x=d),(g x:ℝ))≤(A:ℝ)*B*(d:ℝ)⁻¹ := by
    let T := S.filter (fun x=>g x=d)
    have dp : 0<d := (mem_Icc.mp hd).1
    have dl := Nat.cast_pos (α:=ℝ).mpr dp
    let Q := Icc 1 (A/d) ×ˢ Icc 1 (B/d)
    let f (x : ℕ×ℕ) := (x.1/d,x.2/d)
    have recover (x : ℕ×ℕ) (hx : x∈T) : (f x).1*d=x.1 ∧ (f x).2*d=x.2 := by
      obtain ⟨_,e⟩ := mem_filter.mp hx
      change g x=d at e
      change x.1/d*d=x.1 ∧ x.2/d*d=x.2
      rw [←e]
      exact ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left ..),Nat.div_mul_cancel (Nat.gcd_dvd_right ..)⟩
    have mapping : Set.MapsTo f T (↑Q : Set (ℕ×ℕ)) := by
      intro x hx
      obtain ⟨a,b⟩ := props x (mem_filter.mp hx).1
      obtain ⟨u,v⟩ := recover x hx
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (u.symm ▸ a.1),
        Nat.div_le_div_right a.2⟩,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (v.symm ▸ b.1),Nat.div_le_div_right b.2⟩⟩
    have inj : Set.InjOn f T := by
      intro x hx y hy eq
      exact Prod.ext ((recover x hx).1.symm.trans ((congrArg (fun w : ℕ×ℕ=>w.1*d) eq).trans (recover y hy).1))
        ((recover x hx).2.symm.trans ((congrArg (fun w : ℕ×ℕ=>w.2*d) eq).trans (recover y hy).2))
    have count := card_le_card_of_injOn f mapping inj
    have cnt : (T.card:ℝ)≤((A/d:ℕ):ℝ)*((B/d:ℕ):ℝ) := by
      dsimp only [Q] at count
      simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at count
      exact_mod_cast count
    have iA : ((A/d:ℕ):ℝ)≤A/(d:ℝ) := (le_div_iff₀ dl).mpr (by exact_mod_cast Nat.div_mul_le_self A d)
    have iB : ((B/d:ℕ):ℝ)≤B/(d:ℝ) := (le_div_iff₀ dl).mpr (by exact_mod_cast Nat.div_mul_le_self B d)
    have bd := cnt.trans (mul_le_mul iA iB (Nat.cast_nonneg _) (by positivity))
    change (∑ x∈T,(g x:ℝ))≤_
    rw [sum_congr rfl (fun x hx => congrArg (fun n : ℕ => (n:ℝ)) (show g x=d from (mem_filter.mp hx).2)),
      sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right bd dl.le).trans_eq (by field_simp)
  change (∑ x∈S,(g x:ℝ))≤_
  rw [←sum_fiberwise_of_maps_to (t:=I) into (fun x=>(g x:ℝ))]
  apply (sum_le_sum one).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_sum_bound _) (by positivity)

theorem hurwitz_aspect_budget_identity {H K J L P : ℝ}
    (hp : 0<H) (kp : 0<K) (jp : 0<J) (lp : 0<L) (pp : 0<P) :
    let m := sqrt ((H*K)*(J*L))
    (K*L/m)*(1+(H*L+J*K)/P+min (H/K) (J/L)) =
      sqrt ((K/H)*(L/J))+(m/P)*(K/H+L/J)+sqrt (min ((H/K)/(J/L)) ((J/L)/(H/K))) := by
  let m := sqrt ((H*K)*(J*L))
  have m0 : 0 < m := sqrt_pos.mpr (mul_pos (mul_pos hp kp) (mul_pos jp lp))
  have sqr : m^2=(H*K)*(J*L) := sq_sqrt (by positivity)
  have rat {a b : ℝ} (a0 : 0≤a) (b0 : 0≤b) (e : a^2=b) : a=sqrt b := by nlinarith [sq_sqrt b0,sqrt_nonneg b]
  have e1 : K*L/m=sqrt ((K/H)*(L/J)) := by apply rat (by positivity) (by positivity);field_simp;nlinarith only [sqr]
  have e2 : K*L/m*((H*L+J*K)/P)=(m/P)*(K/H+L/J) := by
    field_simp
    nlinarith only [congrArg (fun t => (K*J+L*H)*t) sqr]
  have e3 : K*L/m*min (H/K) (J/L)=sqrt (min ((H/K)/(J/L)) ((J/L)/(H/K))) := by
    have pos1 := div_pos hp kp
    have pos2 := div_pos jp lp
    rcases le_total (H/K) (J/L) with e|e
    · rw [min_eq_left e,min_eq_left ((div_le_one pos2).mpr e |>.trans ((one_le_div pos1).mpr e))]
      apply rat (by positivity) (by positivity);field_simp
      nlinarith only [sqr,congrArg (fun t => (H*L)*t) sqr]
    · rw [min_eq_right e,min_eq_right ((div_le_one pos1).mpr e |>.trans ((one_le_div pos2).mpr e))]
      apply rat (by positivity) (by positivity);field_simp
      nlinarith only [sqr,congrArg (fun t => (J*K)*t) sqr]
  change (K*L/m)*(1+(H*L+J*K)/P+min (H/K) (J/L))=_
  rw [mul_add,mul_add,mul_one,e2,e3,e1]

end YoungWu
end

-- SameRayBoxes
section
open Real Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzPrimitiveLinearKernel (p a b : ℕ) (s : Bool) (h j : ℕ) : ℂ :=
  if h.Coprime a ∧ j.Coprime b then (hurwitzLinearDiscrepancy p a b s h j:ℂ) else 0

private theorem masked_sum (p a b : ℕ) (s : Bool) (x X y Y : ℕ) :
    (∑ i∈Ioc x X,∑ j∈Ioc y Y,hurwitzPrimitiveLinearKernel p a b s i j)=
    ((∑ i∈(Ioc x X).filter (fun i=>i.Coprime a),∑ j∈(Ioc y Y).filter (fun j=>j.Coprime b),hurwitzLinearDiscrepancy p a b s i j:ℝ):ℂ) := by
  rw [Complex.ofReal_sum,sum_filter]
  apply sum_congr rfl;intro i _
  by_cases h : i.Coprime a
  · rw [ite_eq_left h,Complex.ofReal_sum,sum_filter]
    apply sum_congr rfl;intro j _
    unfold hurwitzPrimitiveLinearKernel
    by_cases k : j.Coprime b
    · simp only [ite_eq_left (And.intro h k),ite_eq_left k]
    · simp only [ite_eq_right (fun e : i.Coprime a ∧ j.Coprime b => k e.2),ite_eq_right k]
  · simp [hurwitzPrimitiveLinearKernel,h]

end YoungWu
end

-- MellinRayCollision
section
open Finset Real
open scoped ComplexConjugate Classical
namespace YoungWu

theorem hurwitz_mellin_signed_pair_replacement {B : ℝ} (bp : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (T : Finset ((ℕ×ℕ)×(ℕ×ℕ))),T⊆hurwitzRayPairs p (p^2) →
      ∀ s t : Bool,
      ‖(∑ z∈T,hurwitzSignedRayWeight p (p^2) (z.1,s)*conj (hurwitzSignedRayWeight p (p^2) (z.2,t)))-
       ∑ z∈T,hurwitzMellinSignedRayWeight p (z.1,s)*conj (hurwitzMellinSignedRayWeight p (z.2,t))‖≤C*(p:ℝ)^(-B) := by
  obtain ⟨A,ap,weights⟩ := hurwitz_signed_ray_l1
  obtain ⟨D,dp,diff⟩ := hurwitz_mellin_signed_ray_l1_tail (by linarith : 0≤B+4)
  refine ⟨2*A*D+D^2,by positivity,fun p _ T sub s t => ?_⟩
  let S := hurwitzUnitRays p (p^2)
  let W (s : Bool) (v : ℕ×ℕ) := hurwitzSignedRayWeight p (p^2) (v,s)
  let M (s : Bool) (v : ℕ×ℕ) := hurwitzMellinSignedRayWeight p (v,s)
  let err (s : Bool) (v : ℕ×ℕ) := ‖W s v-M s v‖
  let E := (p:ℝ)^(-(B+4))
  have P := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e0 : 0≤E := rpow_nonneg P.le _
  have pow (s : Bool) : (∑ v∈S,‖W s v‖)≤A*(p:ℝ)^4 := by
    apply (weights p s).trans
    have logb : 1+log (p:ℝ)≤p := by linarith [log_le_sub_one_of_pos P]
    have w : 0≤1+log (p:ℝ) := by linarith [log_nonneg p1]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w logb 3) (by positivity : 0≤A*p)).trans_eq (by ring)
  have d (s : Bool) : (∑ v∈S,err s v)≤D*E := diff p s
  have model (s : Bool) : (∑ v∈S,‖M s v‖)≤A*(p:ℝ)^4+D*E := by
    have each (v : ℕ×ℕ) : ‖M s v‖≤‖W s v‖+err s v := by
      have z := norm_add_le (W s v) (M s v-W s v)
      rw [add_comm,sub_add_cancel,norm_sub_rev] at z
      exact z
    exact (sum_le_sum fun v _ => each v).trans ((sum_add_distrib ..).le.trans (add_le_add (pow s) (d s)))
  let H (z : (ℕ×ℕ)×(ℕ×ℕ)) := err s z.1*‖W t z.2‖+‖M s z.1‖*err t z.2
  have H0 (z) : 0≤H z := by dsimp [H,err];positivity
  have point (z : (ℕ×ℕ)×(ℕ×ℕ)) : ‖W s z.1*conj (W t z.2)-M s z.1*conj (M t z.2)‖≤H z := by
    have id : W s z.1*conj (W t z.2)-M s z.1*conj (M t z.2)=
        (W s z.1-M s z.1)*conj (W t z.2)+M s z.1*conj (W t z.2-M t z.2) := by rw [map_sub];ring
    rw [id]
    exact (norm_add_le ..).trans_eq (by simp only [norm_mul,Complex.norm_conj,H,err])
  have total : (∑ z∈S×ˢS,H z)=
      (∑ u∈S,err s u)*(∑ v∈S,‖W t v‖)+(∑ u∈S,‖M s u‖)*(∑ v∈S,err t v) := by
    simp only [H,sum_add_distrib,sum_product,sum_mul_sum]
  have cross := add_le_add (mul_le_mul (d s) (pow t) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
    (mul_le_mul (model s) (d t) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
  have pure : (p:ℝ)^4*E=(p:ℝ)^(-B) := by
    dsimp only [E];rw [←rpow_natCast (p:ℝ) 4,←rpow_add P];congr 1;push_cast;ring
  have e1 : E≤1 := rpow_le_one_of_one_le_of_nonpos p1 (by linarith : -(B+4)≤0)
  have small : E^2≤(p:ℝ)^(-B) := (show E^2≤E by nlinarith [mul_nonneg e0 (sub_nonneg.mpr e1)]).trans
    (rpow_le_rpow_of_exponent_le p1 (by linarith : -(B+4) ≤ -B))
  rw [←sum_sub_distrib]
  apply (norm_sum_le ..).trans ((sum_le_sum (fun z _ => point z)).trans ?_)
  apply (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => H0 z)).trans
  change (∑ z∈S×ˢS,H z)≤_
  rw [total]
  apply cross.trans
  calc
    _ = 2*A*D*((p:ℝ)^4*E)+D^2*E^2 := by ring
    _ ≤ _ := by rw [pure,add_mul];exact add_le_add le_rfl (mul_le_mul_of_nonneg_left small (sq_nonneg _))

end YoungWu
end

-- CollisionDivisors
section
open Finset
open scoped ComplexConjugate Classical
namespace YoungWu

def hurwitzSignedArea (p n : ℕ) (s : Bool) : ZMod p := if s then -(n:ZMod p) else n

noncomputable def hurwitzMellinAreaWeight (p : ℕ) (s : Bool) (n : ℕ) : ℂ :=
  let W := fun κ => hurwitzRadialIntegral κ ((n:ℝ)/p)/(Real.sqrt n:ℂ)
  if s then (W 0-W 1)/2 else (W 0+W 1)/2

end YoungWu
end

-- RayWindowVariation
section
open Finset Real
namespace YoungWu


private theorem radial_log_derivative (κ : ℕ) : ∃ D : ℝ,0≤D ∧ ∀ {y : ℝ},0<y →
    DifferentiableAt ℝ (hurwitzRadialIntegral κ) y ∧ ‖(y:ℂ)*deriv (hurwitzRadialIntegral κ) y‖≤D := by
  obtain ⟨A,ap,N⟩ := hurwitz_radial_near_derivative κ (by norm_num : (0:ℝ)<1/4) (by norm_num)
  obtain ⟨B,bp,F⟩ := hurwitz_radial_far_derivative κ 0
  refine ⟨A+B+1,by positivity,fun {y} yp => ?_⟩
  rcases le_total y 1 with lo|hi
  · obtain ⟨df,_,e⟩ := N yp
    have u := norm_sub_le ((y:ℂ)*deriv (hurwitzRadialIntegral κ) y+1) 1
    rw [add_sub_cancel_right,norm_one] at u
    refine ⟨df,?_⟩
    linarith [e.trans (mul_le_of_le_one_right ap (rpow_le_one yp.le lo (by norm_num : (0:ℝ)≤1/4)))]
  · obtain ⟨df,_,e⟩ := F hi
    simp only [neg_zero,rpow_zero,mul_one] at e
    exact ⟨df,by linarith⟩

private theorem inverse_root_step {b r t k : ℝ} (bp : 0<b) (br : b≤r) (rt : r≤t) (k0 : 0≤k)
    (eq : t^2-r^2=k) : |t⁻¹-r⁻¹|≤k/(b*b^2) := by
  have rp := bp.trans_le br
  have tp := rp.trans_le rt
  rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ rp rt)),neg_sub]
  have id : r⁻¹-t⁻¹=k/(r*t*(t+r)) := by
    field_simp [rp.ne',tp.ne',(add_pos tp rp).ne'];nlinarith only [eq]
  rw [id]
  apply div_le_div_of_nonneg_left k0 (by positivity)
  calc
    b*b^2 = b*b*b := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul br (br.trans rt) bp.le rp.le) (by linarith) bp.le (mul_nonneg rp.le tp.le)

private theorem parity_variation (κ : ℕ) : ∃ E : ℝ,0≤E ∧ ∀ {p k H B : ℕ},0<p → 0<k → 0<H → H≤B → B≤2*H →
    hurwitzWindowVariation H B (fun i => hurwitzMellinParityWeight κ p (i,k)) ≤
    E*(1+max 0 (log ((p:ℝ)/((H:ℝ)*k))))/sqrt ((H:ℝ)*k) := by
  obtain ⟨A,ap,F⟩ := mellin_envelope κ (J:=0) le_rfl
  obtain ⟨D,dp,G⟩ := radial_log_derivative κ
  refine ⟨2*A+D,by positivity,fun {p k H B} pn kn hn hb cap => ?_⟩
  let U := hurwitzRadialIntegral κ
  let Q := (H:ℝ)*k
  let b := sqrt Q
  let L := 1+max 0 (log ((p:ℝ)/Q))
  have hr := Nat.cast_pos (α:=ℝ).mpr hn
  have kr := Nat.cast_pos (α:=ℝ).mpr kn
  have pr := Nat.cast_pos (α:=ℝ).mpr pn
  have qp : 0<Q := mul_pos hr kr
  have bp : 0<b := sqrt_pos.mpr qp
  have sq : b^2=Q := sq_sqrt qp.le
  have l1 : 1≤L := by dsimp only [L];linarith [le_max_left (0:ℝ) (log ((p:ℝ)/Q))]
  let q (i : ℕ) := (i:ℝ)*k
  let y (i) := q i/p
  let r (i) := sqrt (q i)
  have qm {i : ℕ} (hi : H ≤ i) : Q≤q i := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) kr.le
  have ac {i : ℕ} (hi : H ≤ i) : ‖U (y i)‖≤A*L := by
    have qi := qp.trans_le (qm hi)
    have a := F (div_pos qi pr)
    rw [rpow_zero,min_self,mul_one,inv_div] at a
    apply a.trans
    dsimp only [L]
    gcongr
    exact qm hi
  have val (i) : hurwitzMellinParityWeight κ p (i,k)=U (y i)/(r i:ℂ) := by
    simp only [hurwitzMellinParityWeight,hurwitzRayArea,Nat.cast_mul,U,r,y,q]
  have endb : ‖hurwitzMellinParityWeight κ p (B,k)‖≤A*L/b := by
    rw [val,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div₀ (by positivity) (ac hb) bp (sqrt_le_sqrt (qm hb))
  have step (i : ℕ) (hi : i∈Ioc H (B-1)) :
      ‖hurwitzMellinParityWeight κ p (i+1,k)-hurwitzMellinParityWeight κ p (i,k)‖≤(D+A*L)/(H*b) := by
    have h := (mem_Ioc.mp hi).1.le
    have qi := qp.trans_le (qm h)
    have yr := div_pos qi pr
    have di : y (i+1)-y i=(k:ℝ)/p := by dsimp only [y,q];push_cast;ring
    have yl : y i≤y (i+1) := by linarith [div_pos kr pr]
    have yb : Q/p≤y i := div_le_div_of_nonneg_right (qm h) pr.le
    have yp : 0<Q/(p:ℝ) := div_pos qp pr
    have gd (w : ℝ) (hw : w∈Set.Icc (y i) (y (i+1))) := G (yr.trans_le hw.1)
    have sl : ‖U (y (i+1))-U (y i)‖≤D/H := by
      have a := norm_image_sub_le_of_norm_deriv_le_segment' (f:=U) (a:=y i) (b:=y (i+1))
        (fun w hw => (gd w hw).1.hasDerivAt.hasDerivWithinAt) (C:=D/(Q/p)) (fun w hw => ?_)
        (y (i+1)) ⟨yl,le_rfl⟩
      · rw [di] at a
        exact a.trans_eq (by dsimp only [Q];field_simp)
      · have wl := yb.trans hw.1
        have wp := yp.trans_le wl
        have eq := (gd w ⟨hw.1,hw.2.le⟩).2
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp] at eq
        apply (le_div_iff₀ yp).mpr
        exact (mul_le_mul_of_nonneg_left wl (norm_nonneg _)).trans ((mul_comm ..).le.trans eq)
    have br : b≤r i := sqrt_le_sqrt (qm h)
    have rt : r i≤r (i+1) := sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) kr.le)
    have iq : (r (i+1))^2-(r i)^2=k := by dsimp [r,q];rw [sq_sqrt (by positivity),sq_sqrt (by positivity)];push_cast;ring
    have inv := inverse_root_step bp br rt kr.le iq
    have idem : (k:ℝ)/(b*b^2)=(H*b)⁻¹ := by rw [sq];dsimp only [Q];field_simp
    rw [idem] at inv
    rw [val,val]
    have alg : U (y (i+1))/(r (i+1):ℂ)-U (y i)/(r i:ℂ)=
        (U (y (i+1))-U (y i))/(r (i+1):ℂ)+U (y i)*(((r (i+1))⁻¹-(r i)⁻¹:ℝ):ℂ) := by
      push_cast;ring
    rw [alg]
    apply (norm_add_le ..).trans
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (div_le_div₀ (by positivity) sl bp (br.trans rt))
      (mul_le_mul (ac h) inv (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have card : ((Ioc H (B-1)).card:ℝ)≤H := by rw [Nat.card_Ioc];exact_mod_cast (show B-1-H≤H by omega)
  have bound := (sum_le_sum step).trans (show (∑ _i∈Ioc H (B-1),(D+A*L)/(H*b))≤(D+A*L)/b by
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq (by field_simp))
  apply (add_le_add endb bound).trans
  change A*L/b+(D+A*L)/b≤(2*A+D)*L/b
  rw [←add_div];apply div_le_div_of_nonneg_right _ bp.le
  nlinarith [mul_nonneg dp (sub_nonneg.mpr l1)]

theorem hurwitz_window_variation_linear (H B : ℕ) (f g : ℕ→ℂ) (a b : ℂ) :
    hurwitzWindowVariation H B (fun i => a*f i+b*g i)≤
      ‖a‖*hurwitzWindowVariation H B f+‖b‖*hurwitzWindowVariation H B g := by
  have first := (norm_add_le (a*f B) (b*g B)).trans_eq (by rw [norm_mul,norm_mul])
  have step (i : ℕ) : ‖(a*f (i+1)+b*g (i+1))-(a*f i+b*g i)‖≤
      ‖a‖*‖f (i+1)-f i‖+‖b‖*‖g (i+1)-g i‖ := by
    rw [show (a*f (i+1)+b*g (i+1))-(a*f i+b*g i)=a*(f (i+1)-f i)+b*(g (i+1)-g i) by ring]
    exact (norm_add_le ..).trans_eq (by rw [norm_mul,norm_mul])
  apply (add_le_add first (sum_le_sum fun i (_ : i∈Ioc H (B-1)) => step i)).trans_eq
  rw [sum_add_distrib,←mul_sum,←mul_sum];dsimp only [hurwitzWindowVariation];ring

theorem hurwitz_window_variation_conj (H B : ℕ) (f : ℕ→ℂ) :
    hurwitzWindowVariation H B (fun i => (starRingEnd ℂ) (f i))=hurwitzWindowVariation H B f := by
  simp only [hurwitzWindowVariation,←map_sub,Complex.norm_conj]

theorem hurwitz_mellin_signed_window_variation :
    ∃ E : ℝ,0≤E ∧ ∀ {p k H B : ℕ},0<p → 0<k → 0<H → H≤B → B≤2*H → ∀ s : Bool,
    hurwitzWindowVariation H B (fun i => hurwitzMellinSignedRayWeight p ((i,k),s)) ≤
    E*(1+max 0 (log ((p:ℝ)/((H:ℝ)*k))))/sqrt ((H:ℝ)*k) := by
  obtain ⟨A,ap,F⟩ := parity_variation 0
  obtain ⟨D,dp,G⟩ := parity_variation 1
  refine ⟨(A+D)/2,by positivity,fun {p k H B} pp kp hp hb cap s => ?_⟩
  let f (i : ℕ) := hurwitzMellinParityWeight 0 p (i,k)
  let g (i : ℕ) := hurwitzMellinParityWeight 1 p (i,k)
  let a : ℂ := 1/2
  let b : ℂ := if s then -(1/2) else 1/2
  have rwf (i : ℕ) : hurwitzMellinSignedRayWeight p ((i,k),s)=a*f i+b*g i := by
    cases s <;> simp only [hurwitzMellinSignedRayWeight,Bool.false_eq_true,ite_false,ite_true,a,b,f,g] <;> ring
  have na : ‖a‖=(1/2:ℝ) := by simp [a]
  have nb : ‖b‖=(1/2:ℝ) := by cases s <;> simp [b]
  simp_rw [rwf]
  have v := hurwitz_window_variation_linear H B f g a b
  rw [na,nb] at v
  exact v.trans ((add_le_add (mul_le_mul_of_nonneg_left (F pp kp hp hb cap) (by norm_num : (0:ℝ)≤1/2))
    (mul_le_mul_of_nonneg_left (G pp kp hp hb cap) (by norm_num : (0:ℝ)≤1/2))).trans_eq (by ring))

end YoungWu
end

-- SameRayPhysical
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzSameMellinError (p H J : ℕ) (s t : Bool) (z : ℕ×ℕ) : ℂ :=
  ∑ h∈Ioc H (H+H),∑ j∈Ioc J (J+J),
    (hurwitzMellinSignedRayWeight p ((h,z.1),s)*conj (hurwitzMellinSignedRayWeight p ((j,z.2),t)))*
    hurwitzPrimitiveLinearKernel p z.1 z.2 (s.xor t) h j

noncomputable def hurwitzSameAspectCost (p H K J L : ℝ) :=
  sqrt ((K/H)*(L/J))+(sqrt ((H*K)*(J*L))/p)*(K/H+L/J)+sqrt (min ((H/K)/(J/L)) ((J/L)/(H/K)))

end YoungWu
end

-- SamePhysicalPairs
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

private def joinRay (w : (ℕ×ℕ)×(ℕ×ℕ)) : (ℕ×ℕ)×(ℕ×ℕ) := ((w.2.1,w.1.1),(w.2.2,w.1.2))

private theorem join_inj : Function.Injective joinRay := by
  rintro ⟨⟨a,b⟩,⟨h,j⟩⟩ ⟨⟨c,d⟩,⟨i,l⟩⟩ e
  obtain ⟨lft,rgt⟩ := Prod.mk.inj e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj lft
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj rgt
  rfl

noncomputable def hurwitzSameRayPairs (H J : ℕ) (S : Finset (ℕ×ℕ)) :=
  (((S×ˢ(Ioc H (H+H) ×ˢ Ioc J (J+J))).filter
    (fun w => w.2.1.Coprime w.1.1 ∧ w.2.2.Coprime w.1.2)).image joinRay)

private theorem sign_iff (p : ℕ) [Fact p.Prime] (s t : Bool) {a b h j : ℕ}
    (hn : (h:ZMod p)≠0) (jn : (j:ZMod p)≠0) :
    hurwitzSignedRayResidue p ((h,a),s)=hurwitzSignedRayResidue p ((j,b),t) ↔
      (b:ZMod p)*h=(if s.xor t then -(a:ZMod p)*j else (a:ZMod p)*j) := by
  cases s <;> cases t <;> simp only [hurwitzSignedRayResidue,Bool.xor_false,Bool.xor_true,Bool.not_false,
    Bool.not_true,Bool.false_eq_true,ite_false,ite_true,div_eq_div_iff hn jn] <;> constructor <;> intro e <;>
      first | linear_combination e | linear_combination -e

noncomputable def hurwitzSignedPairDiscrepancy (p : ℕ) [Fact p.Prime] (T : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (s t : Bool) (W : (ℕ×ℕ)×Bool→ℂ) : ℂ :=
  (∑ z∈T.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)),W (z.1,s)*conj (W (z.2,t)))-
  (1/(p:ℂ))*(∑ z∈T,W (z.1,s)*conj (W (z.2,t)))

private theorem difference_flat {p : ℕ} [Fact p.Prime] {T : Finset ((ℕ×ℕ)×(ℕ×ℕ))} (s t : Bool)
    (W : (ℕ×ℕ)×Bool→ℂ) :
    hurwitzSignedPairDiscrepancy p T s t W =
    ∑ z∈T,(W (z.1,s)*conj (W (z.2,t)))*(((if hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t) then (1:ℝ) else 0)-1/p:ℝ):ℂ) := by
  unfold hurwitzSignedPairDiscrepancy
  rw [sum_filter,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro z _
  by_cases e : hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)
  · simp only [ite_eq_left e,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_natCast];ring
  · simp only [ite_eq_right e,Complex.ofReal_sub,Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_natCast];ring

theorem hurwitz_same_mellin_fiber (p H J : ℕ) [Fact p.Prime] (hP : H+H<p) (jP : J+J<p)
    (S : Finset (ℕ×ℕ)) (s t : Bool) :
    hurwitzSignedPairDiscrepancy p (hurwitzSameRayPairs H J S) s t (hurwitzMellinSignedRayWeight p)=
    ∑ z∈S,hurwitzSameMellinError p H J s t z := by
  rw [difference_flat,hurwitzSameRayPairs,sum_image join_inj.injOn,sum_filter,sum_product]
  apply sum_congr rfl;intro z _
  rw [hurwitzSameMellinError,sum_product]
  apply sum_congr rfl;intro h hh
  apply sum_congr rfl;intro j jj
  have un {n : ℕ} (np : 0<n) (nl : n<p) : (n:ZMod p)≠0:= fun eq => Nat.not_dvd_of_pos_of_lt np nl ((ZMod.natCast_eq_zero_iff ..).mp eq)
  have e := sign_iff p s t (a:=z.1) (b:=z.2) (un (Nat.zero_lt_of_lt (mem_Ioc.mp hh).1) ((mem_Ioc.mp hh).2.trans_lt hP))
    (un (Nat.zero_lt_of_lt (mem_Ioc.mp jj).1) ((mem_Ioc.mp jj).2.trans_lt jP))
  dsimp only [joinRay,hurwitzPrimitiveLinearKernel,hurwitzLinearDiscrepancy]
  by_cases cop : h.Coprime z.1 ∧ j.Coprime z.2
  · simp only [ite_eq_left cop,e]
  · simp only [ite_eq_right cop,mul_zero]

theorem hurwitz_pair_discrepancy_replacement {B : ℝ} (bp : 0≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] (T : Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    T⊆hurwitzRayPairs p (p^2) → ∀ s t : Bool,
    ‖hurwitzSignedPairDiscrepancy p T s t (hurwitzSignedRayWeight p (p^2))-
       hurwitzSignedPairDiscrepancy p T s t (hurwitzMellinSignedRayWeight p)‖≤C*(p:ℝ)^(-B) := by
  obtain ⟨C,c0,F⟩ := hurwitz_mellin_signed_pair_replacement bp
  refine ⟨2*C,by positivity,?_⟩
  intro p _ T sub s t
  let P := T.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t))
  let V (U : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (W : (ℕ×ℕ)×Bool→ℂ) := ∑ z∈U,W (z.1,s)*conj (W (z.2,t))
  let W := hurwitzSignedRayWeight p (p^2)
  let M := hurwitzMellinSignedRayWeight p
  have eq : (V P W-V T W/(p:ℂ))-(V P M-V T M/(p:ℂ))=(V P W-V P M)-(V T W-V T M)/(p:ℂ) := by ring
  change ‖(V P W-1/(p:ℂ)*V T W)-(V P M-1/(p:ℂ)*V T M)‖≤_
  rw [show 1/(p:ℂ)*V T W=V T W/(p:ℂ) by ring,show 1/(p:ℂ)*V T M=V T M/(p:ℂ) by ring,eq]
  apply (norm_sub_le ..).trans
  rw [norm_div,Complex.norm_natCast]
  apply (add_le_add (F p P ((filter_subset ..).trans sub) s t)
    ((div_le_self (norm_nonneg _) (show (1:ℝ)≤p by exact_mod_cast (Fact.out : p.Prime).one_le)).trans (F p T sub s t))).trans_eq
  ring

end YoungWu
end

-- SameRaySaving
section
open Finset Real
namespace YoungWu

theorem hurwitz_aspect_cost_bound {p H K J L R T : ℝ} (_pp : 0<p) (hp : 0<H) (kp : 0<K)
    (jp : 0<J) (lp : 0<L) (r1 : 1≤R) (t0 : 0≤T) (prod : sqrt ((H*K)*(J*L))/p≤R)
    (first : R*(K/H)≤T) (second : R*(L/J)≤T)
    (gap : min ((H/K)/(J/L)) ((J/L)/(H/K))≤T^2) :
    hurwitzSameAspectCost p H K J L≤4*T := by
  have kh := div_nonneg kp.le hp.le
  have lj := div_nonneg lp.le jp.le
  have a := (le_mul_of_one_le_left kh r1).trans first
  have b := (le_mul_of_one_le_left lj r1).trans second
  have s1 := (sqrt_le_left t0).mpr (mul_le_mul a b lj t0 |>.trans_eq (sq T).symm)
  have s2 := (sqrt_le_left t0).mpr gap
  have m := mul_le_mul_of_nonneg_right prod (add_nonneg kh lj)
  rw [mul_add] at m
  unfold hurwitzSameAspectCost
  linarith only [s1,s2,m,first,second]

end YoungWu
end

-- WeightedGcd
section
open Finset Real
open scoped Classical
namespace YoungWu

theorem hurwitz_weighted_gcd_average :
    ∃ C : ℝ,0≤C ∧ ∀ {p A B : ℕ},1≤p → A≤p → B≤p → ∀ (S : Finset (ℕ×ℕ)),
    S⊆Icc 1 A ×ˢ Icc 1 B →
    (∑ z∈S,hurwitzTau z.1*hurwitzTau z.2*(Nat.gcd z.1 z.2:ℝ))≤
      C*((A:ℝ)*B)*(1+log (p:ℝ))^9 := by
  obtain ⟨D,d0,H⟩ := FouvryRadziwill.sum_tau_pow_le 1
  obtain ⟨E,e0,G⟩ := FouvryRadziwill.sum_tau_pow_div_le 2
  refine ⟨D^2*E,by positivity,?_⟩
  intro p A B pp ap bp S sub
  let W := 1+log (p:ℝ)
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  have w1 : 1≤W := by dsimp [W];linarith [log_nonneg p1]
  have w0 := zero_le_one.trans w1
  have lg {X : ℕ} (xp : 0<X) (xl : X≤p) : 0≤log (2*(X:ℝ)) ∧ log (2*(X:ℝ))≤W := by
    have X1 : (1:ℝ)≤X := by exact_mod_cast xp
    have X0 := zero_lt_one.trans_le X1
    refine ⟨log_nonneg (by linarith),?_⟩
    rw [log_mul (by norm_num) X0.ne'];dsimp [W]
    exact add_le_add (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) (log_le_log X0 (by exact_mod_cast xl))
  have tsum {X : ℕ} (xp : 0<X) (xl : X≤p) : (∑ n∈Icc 1 X,hurwitzTau n)≤D*(X:ℝ)*W^2 := by
    have h := H X (by exact_mod_cast xp)
    simp only [Nat.floor_natCast,pow_one] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lg xp xl).1 (lg xp xl).2 2) (by positivity)
  let I := Icc 1 (min A B)
  let g (z : ℕ×ℕ) := Nat.gcd z.1 z.2
  have facts (z : ℕ×ℕ) (hz : z∈S) : (1≤z.1 ∧ z.1≤A) ∧ (1≤z.2 ∧ z.2≤B) :=
    ⟨mem_Icc.mp (mem_product.mp (sub hz)).1,mem_Icc.mp (mem_product.mp (sub hz)).2⟩
  have into (z : ℕ×ℕ) (hz : z∈S) : g z∈I := by
    obtain ⟨a,b⟩ := facts z hz
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ a.1,le_min ((Nat.gcd_le_left _ a.1).trans a.2) ((Nat.gcd_le_right _ b.1).trans b.2)⟩
  have layer (d : ℕ) (hd : d∈I) :
      (∑ z∈S.filter (fun z=>g z=d),hurwitzTau z.1*hurwitzTau z.2*(g z:ℝ))≤
        (D^2*((A:ℝ)*B)*W^4)*(hurwitzTau d^2/d) := by
    let T := S.filter (fun z=>g z=d)
    let Q := Icc 1 (A/d) ×ˢ Icc 1 (B/d)
    let f (z : ℕ×ℕ) := (z.1/d,z.2/d)
    have dp := (mem_Icc.mp hd).1
    have da := (le_min_iff.mp (mem_Icc.mp hd).2).1
    have db := (le_min_iff.mp (mem_Icc.mp hd).2).2
    have dR := Nat.cast_pos (α:=ℝ).mpr dp
    have recov (z : ℕ×ℕ) (hz : z∈T) : (f z).1*d=z.1 ∧ (f z).2*d=z.2 := by
      change z.1/d*d=z.1 ∧ z.2/d*d=z.2
      have dc : g z=d := (mem_filter.mp hz).2
      rw [←dc]
      exact ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left ..),Nat.div_mul_cancel (Nat.gcd_dvd_right ..)⟩
    have map (z : ℕ×ℕ) (hz : z∈T) : f z∈Q := by
      obtain ⟨a,b⟩ := facts z (mem_filter.mp hz).1
      obtain ⟨u,v⟩ := recov z hz
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (u.symm ▸ a.1),Nat.div_le_div_right a.2⟩,
        mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (v.symm ▸ b.1),Nat.div_le_div_right b.2⟩⟩
    have inj : Set.InjOn f T := by
      intro x hx y hy eq
      exact Prod.ext ((recov x hx).1.symm.trans ((congrArg (fun w : ℕ×ℕ=>w.1*d) eq).trans (recov y hy).1))
        ((recov x hx).2.symm.trans ((congrArg (fun w : ℕ×ℕ=>w.2*d) eq).trans (recov y hy).2))
    let F (z : ℕ×ℕ) := hurwitzTau z.1*hurwitzTau z.2
    have each (z : ℕ×ℕ) (hz : z∈T) : hurwitzTau z.1*hurwitzTau z.2*(g z:ℝ)≤
        (hurwitzTau d^2*d)*F (f z) := by
      obtain ⟨u,v⟩ := recov z hz
      have mem := map z hz
      have h := FouvryRadziwill.tau_mul_le (f z).1 d (mem_Icc.mp (mem_product.mp mem).1).1 dp
      have k := FouvryRadziwill.tau_mul_le (f z).2 d (mem_Icc.mp (mem_product.mp mem).2).1 dp
      rw [u] at h;rw [v] at k
      change hurwitzTau z.1≤hurwitzTau (f z).1*hurwitzTau d at h
      change hurwitzTau z.2≤hurwitzTau (f z).2*hurwitzTau d at k
      have pq := mul_le_mul h k (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [show g z=d from (mem_filter.mp hz).2]
      exact (mul_le_mul_of_nonneg_right pq dR.le).trans_eq (by dsimp only [F];ring)
    have inside : T.image f⊆Q := by intro z hz;obtain ⟨y,hy,rfl⟩ := mem_image.mp hz;exact map _ hy
    have qsum : (∑ z∈Q,F z)=(∑ a∈Icc 1 (A/d),hurwitzTau a)*(∑ b∈Icc 1 (B/d),hurwitzTau b) := by
      dsimp only [Q,F];rw [sum_product,Finset.sum_mul];apply sum_congr rfl;intro a _;rw [Finset.mul_sum]
    have row {X : ℕ} (dx : d≤X) (xl : X≤p) : (∑ n∈Icc 1 (X/d),hurwitzTau n)≤D*((X:ℝ)/d)*W^2 := by
      have dx1 : 1≤X/d := (Nat.le_div_iff_mul_le dp).mpr (by simpa using dx)
      have ub : ((X/d:ℕ):ℝ)≤(X:ℝ)/d := (le_div_iff₀ dR).mpr (by exact_mod_cast Nat.div_mul_le_self X d)
      exact (tsum dx1 ((Nat.div_le_self ..).trans xl)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ub d0.le) (sq_nonneg _))
    apply (sum_le_sum each).trans
    rw [←mul_sum,←sum_image inj]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inside (fun z _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (mul_nonneg (sq_nonneg _) dR.le)).trans
    rw [qsum]
    have ar := mul_le_mul (row da ap) (row db bp) (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
    exact (mul_le_mul_of_nonneg_left ar (mul_nonneg (sq_nonneg _) dR.le)).trans_eq (by field_simp)
  by_cases non : 1 ≤ min A B
  · have mx := (min_le_left A B).trans ap
    have h := G ((min A B:ℕ):ℝ) (by exact_mod_cast non)
    simp only [Nat.floor_natCast,show 2^2+1=5 by decide] at h
    have gsum := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lg non mx).1 (lg non mx).2 5) e0.le)
    change (∑ z∈S,hurwitzTau z.1*hurwitzTau z.2*(g z:ℝ))≤_
    rw [←sum_fiberwise_of_maps_to (t:=I) into (fun z=>hurwitzTau z.1*hurwitzTau z.2*(g z:ℝ))]
    apply (sum_le_sum layer).trans
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left gsum (by positivity : 0≤D^2*((A:ℝ)*B)*W^4)).trans_eq (by ring)
  · have empty := Finset.eq_empty_iff_forall_notMem.mpr (fun z hz => non ((mem_Icc.mp (into z hz)).1.trans (mem_Icc.mp (into z hz)).2))
    rw [empty,sum_empty];positivity

end YoungWu
end

-- AbsoluteLowProduct
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

theorem hurwitz_primitive_absolute_bucket_saving {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {δ : ℝ},0≤δ →
    ∀ (S : Finset ((ℕ×ℕ)×(ℕ×ℕ))), (∀ z∈S,z∈hurwitzRayPairs p (p^2) ∧ z.1≠z.2 ∧
      hurwitzPrimitiveCrossArea z≤(p:ℝ)^(2-2*δ)) →
    hurwitzRayAbsoluteBucket p (p^2) S≤C*(p:ℝ)^(-δ+ε) := by
  let t := ε/2
  have tp : 0<t := by dsimp [t];linarith
  obtain ⟨A,a0,am⟩ := hurwitz_primitive_cross_mass tp
  obtain ⟨D,d0,wm⟩ := hurwitz_signed_ray_decay
  let L := (1+6/t)^6
  have l0 : 0≤L := by dsimp [L];positivity
  refine ⟨4*D^2*A*L,by positivity,?_⟩
  intro p _ δ dp S ok
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have p0 := zero_lt_one.trans_le p1
  let W := 1+log (p:ℝ)
  have w1 : 1≤W := by dsimp [W];linarith [log_nonneg p1]
  have w0 := zero_le_one.trans w1
  have logbd : W^2≤L*(p:ℝ)^t := (pow_le_pow_right₀ w1 (by decide : 2≤6)).trans (hurwitz_log_six tp p1)
  have point {v : ℕ×ℕ} (hv : v∈hurwitzUnitRays p (p^2)) (s : Bool) :
      ‖hurwitzSignedRayWeight p (p^2) (v,s)‖≤D*W/sqrt (hurwitzRayArea v) :=
    (wm p hv s).trans (mul_le_of_le_one_right (div_nonneg (mul_nonneg d0 w0) (sqrt_nonneg _)) (min_le_left ..))
  have row (s t' : Bool) :
      (∑ z∈S.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t')),
        ‖hurwitzSignedRayWeight p (p^2) (z.1,s)‖*‖hurwitzSignedRayWeight p (p^2) (z.2,t')‖) ≤
      (D^2*W^2)*(A*(p:ℝ)^(-δ+t)) := by
    let T := S.filter (fun z => hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t'))
    have m := am p s t' dp T (by
      intro z hz;obtain ⟨inS,eq⟩ := mem_filter.mp hz
      obtain ⟨pair,ne,bd⟩ := ok z inS
      exact ⟨(mem_product.mp pair).1,(mem_product.mp pair).2,ne,eq,bd⟩)
    apply le_trans _ (mul_le_mul_of_nonneg_left m (mul_nonneg (sq_nonneg D) (sq_nonneg W)))
    rw [mul_sum]
    apply sum_le_sum;intro z hz
    obtain ⟨a,b⟩ := mem_product.mp (ok z (mem_filter.mp hz).1).1
    apply (mul_le_mul (point a s) (point b t') (norm_nonneg _) (div_nonneg (mul_nonneg d0 w0) (sqrt_nonneg _))).trans_eq
    rw [sqrt_mul (show 0≤hurwitzRayArea z.1 from Nat.cast_nonneg _),div_mul_div_comm];ring
  unfold hurwitzRayAbsoluteBucket
  apply (sum_le_sum (fun s _ => sum_le_sum (fun t' _ => row s t'))).trans
  simp only [Fintype.sum_bool]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left logbd (sq_nonneg D)) (mul_nonneg a0 (rpow_nonneg p0.le (-δ+t)))
  rw [show -δ+ε=t+(-δ+t) by dsimp [t];ring,rpow_add p0 t (-δ+t)]
  nlinarith only [h]

end YoungWu
end

-- LayerAbel
section
open Finset
open scoped Classical
namespace YoungWu

def hurwitzAbelDifference (F : ℕ→ℂ) (E r : ℕ) :=
  (if r≤E then F r else 0)-(if r+1≤E then F (r+1) else 0)

private theorem recover (F : ℕ→ℂ) {x E h : ℕ} (hh : h∈Ioc x E) :
    (∑ r∈Ioc x E,if h≤r then hurwitzAbelDifference F E r else 0)=F h := by
  have a := mem_Ioc.mp hh
  rw [←sum_filter]
  have eq : (Ioc x E).filter (fun r=>h≤r)=Icc h E := by ext r;simp only [mem_filter,mem_Ioc,mem_Icc];omega
  let f (r : ℕ) := if r≤E then F r else 0
  rw [eq,←Ico_add_one_right_eq_Icc]
  change (∑ r∈Ico h (E+1),(f r-f (r+1)))=F h
  rw [sum_Ico_eq_sub _ (by omega),sum_range_sub',sum_range_sub']
  simp [f,a.2]

end YoungWu
end
