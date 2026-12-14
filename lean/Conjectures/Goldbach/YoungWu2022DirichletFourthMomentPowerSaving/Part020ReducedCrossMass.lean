import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

-- ReducedCrossMass
section
open Finset Real
open scoped Classical
namespace YoungWu

def hurwitzCrossContent (x : ℕ×ℕ) := Nat.gcd x.1 x.2
def hurwitzReducedCross (x : ℕ×ℕ) : ℕ×ℕ :=
  (x.1/hurwitzCrossContent x,x.2/hurwitzCrossContent x)

theorem hurwitz_cross_reconstitute (x : ℕ×ℕ) :
    (hurwitzReducedCross x).1*hurwitzCrossContent x=x.1 ∧
    (hurwitzReducedCross x).2*hurwitzCrossContent x=x.2 :=
  ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left ..),Nat.div_mul_cancel (Nat.gcd_dvd_right ..)⟩

private theorem scalar_mass {θ : ℝ} (tp : 0<θ) :
    ∃ B : ℝ,0≤B ∧ ∀ (p : ℕ) [NeZero p] (s : Bool) {δ : ℝ},0≤δ →
    ∀ (S : Finset (ℕ×ℕ)), (∀ x∈S,0<x.1 ∧ 0<x.2 ∧ x.1≠x.2 ∧
      (x.2:ZMod p)=(if s then -(x.1:ZMod p) else x.1) ∧
      (x.1:ℝ)*x.2≤(p:ℝ)^(2-2*δ)) →
    (∑ x∈S,1/sqrt ((x.1:ℝ)*x.2))≤B*(p:ℝ)^(-δ+θ) := by
  obtain ⟨B,b0,H⟩ := hurwitz_sparse_double_power tp
  refine ⟨B,b0,?_⟩
  intro p _ s δ d0 S ok
  have p0 := Nat.cast_pos (α:=ℝ).mpr (NeZero.pos p)
  have p1 : (1:ℝ)≤p := by exact_mod_cast NeZero.pos p
  let W (x : ℕ×ℕ) := (x.1:ℝ)^(-(1+θ))*(x.2:ℝ)^(-(1+θ))
  let m := (p:ℝ)^((2-2*δ)*(1/2+θ))
  have b : (∑ x∈S,W x)≤B*(p:ℝ)^(-(1+θ)) := by
    apply le_trans _ (H p s S (fun x hx => ⟨(ok x hx).1,(ok x hx).2.1,(ok x hx).2.2.1⟩))
    apply sum_le_sum;intro x hx;rw [ite_eq_left (ok x hx).2.2.2.1]
  have one (x : ℕ×ℕ) (hx : x∈S) : 1/sqrt ((x.1:ℝ)*x.2)≤ m*W x := by
    obtain ⟨a,b,_,_,cap⟩ := ok x hx
    let q := (x.1:ℝ)*x.2
    have qp : 0<q := mul_pos (Nat.cast_pos.mpr a) (Nat.cast_pos.mpr b)
    have qw : W x=q^(-(1+θ)) := (mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm
    have bd : q^(1/2+θ)≤ m :=
      (rpow_le_rpow qp.le cap (by linarith)).trans_eq (rpow_mul p0.le _ _).symm
    rw [qw]
    apply le_trans _ (mul_le_mul_of_nonneg_right bd (rpow_nonneg qp.le _))
    rw [←rpow_add qp,show 1/2+θ+ -(1+θ)= -(1/2:ℝ) by ring,rpow_neg qp.le,←sqrt_eq_rpow]
    exact le_of_eq (one_div _)
  apply (sum_le_sum one).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left b (rpow_nonneg p0.le _)).trans
  rw [mul_left_comm,←rpow_add p0]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1 (by nlinarith [mul_nonneg d0 tp.le])) b0

open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

theorem hurwitz_reduced_scalar_mass {θ : ℝ} (tp : 0<θ) :
    ∃ B : ℝ,0≤B ∧ ∀ (p : ℕ) [NeZero p] (s : Bool) {δ : ℝ},0≤δ →
    ∀ (S : Finset (ℕ×ℕ)), (∀ x∈S,let y := hurwitzReducedCross x
      0<x.1 ∧ hurwitzCrossContent x≤p^4 ∧ 0<y.1 ∧ 0<y.2 ∧ y.1≠y.2 ∧
      (y.2:ZMod p)=(if s then -(y.1:ZMod p) else y.1) ∧ (y.1:ℝ)*y.2≤(p:ℝ)^(2-2*δ)) →
    (∑ x∈S,1/sqrt ((x.1:ℝ)*x.2))≤B*(1+4*log p)*(p:ℝ)^(-δ+θ) := by
  obtain ⟨B,b0,H⟩ := scalar_mass tp
  refine ⟨B,b0,?_⟩
  intro p _ s δ d0 S ok
  let I := Icc 1 (p^4)
  let f (x : ℕ×ℕ) := 1/sqrt ((x.1:ℝ)*x.2)
  have into (x : ℕ×ℕ) (hx : x∈S) : hurwitzCrossContent x∈I :=
    mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (ok _ hx).1,(ok _ hx).2.1⟩
  have layer (d : ℕ) (_hd : d∈I) : (∑ x∈S.filter (fun x => hurwitzCrossContent x=d),f x) ≤
      (d:ℝ)⁻¹*(B*(p:ℝ)^(-δ+θ)) := by
    let T := S.filter (fun x => hurwitzCrossContent x=d)
    let U := T.image hurwitzReducedCross
    have reconstruct (x : ℕ×ℕ) (hx : x∈T) : (hurwitzReducedCross x).1*d=x.1 ∧ (hurwitzReducedCross x).2*d=x.2 := by
      have e : hurwitzCrossContent x=d := (mem_filter.mp hx).2
      rw [←e];exact hurwitz_cross_reconstitute x
    have inj : Set.InjOn hurwitzReducedCross T := by
      intro x hx y hy e
      exact Prod.ext ((reconstruct x hx).1.symm.trans ((congrArg (fun w : ℕ×ℕ => w.1*d) e).trans (reconstruct y hy).1))
        ((reconstruct x hx).2.symm.trans ((congrArg (fun w : ℕ×ℕ => w.2*d) e).trans (reconstruct y hy).2))
    have eval (x : ℕ×ℕ) (hx : x∈T) : f x=(d:ℝ)⁻¹*f (hurwitzReducedCross x) := by
      let y := hurwitzReducedCross x
      have ex : (x.1:ℝ)=y.1*(d:ℝ) := by exact_mod_cast (reconstruct x hx).1.symm
      have ey : (x.2:ℝ)=y.2*(d:ℝ) := by exact_mod_cast (reconstruct x hx).2.symm
      dsimp only [f];rw [ex,ey,show (y.1*(d:ℝ))*(y.2*d)=((d:ℝ)^2)*((y.1:ℝ)*y.2) by ring,
        sqrt_mul (sq_nonneg _),sqrt_sq (Nat.cast_nonneg _)]
      simp only [one_div,mul_inv_rev];ring
    have m := H p s d0 U (by
      intro y hy;obtain ⟨x,hx,rfl⟩ := mem_image.mp hy;exact (ok x (mem_filter.mp hx).1).2.2)
    calc
      _ = ∑ x∈T,(d:ℝ)⁻¹*f (hurwitzReducedCross x) := sum_congr rfl eval
      _ = (d:ℝ)⁻¹*∑ y∈U,f y := by rw [←mul_sum,sum_image inj]
      _ ≤ _ := mul_le_mul_of_nonneg_left m (by positivity)
  change (∑ x∈S,f x)≤_
  rw [←sum_fiberwise_of_maps_to (t:=I) into f]
  apply (sum_le_sum layer).trans
  rw [←sum_mul]
  have hm := harmonic_sum_bound (p^4)
  rw [Nat.cast_pow,log_pow] at hm
  exact (mul_le_mul_of_nonneg_right hm (mul_nonneg b0 (rpow_nonneg (Nat.cast_nonneg _) _))).trans_eq (by push_cast;ring)

end YoungWu
end
