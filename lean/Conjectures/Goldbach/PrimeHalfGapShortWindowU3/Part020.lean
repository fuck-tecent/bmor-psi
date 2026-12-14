import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part005
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part016
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part018
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part019
import Main
import Mathlib

/- FourPrimeTensorActualFirstMoment.  -/
section
open Finset Filter HalfGapFour.Window
namespace PrimeHalfGap.Dispersion.Geometry
open SmallInput MovingScale PhaseTransfer

theorem center_linear_lambda_first_moment (A:ℕ) (hA:A+3<192) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ X:ℕ in atTop, let H:=width X; let z:=cutoff 192 X
      ∀ M:ℕ, X≤M → M≤2*X → ∀ θ:ℝ, (Real.log X)^A *
        ‖∑ m∈Ioc M (M+H),cis (θ*m)*(triple (lambdaWeight-Wheel.weight z) weight weight H m:ℂ)‖
        ≤ ε*(H:ℝ)^2 := by
  let η:=ε/1148
  have hη : 0<η:=by dsimp [η];positivity
  filter_upwards [small_cyclic_dft_saving (A+3) hA hη,pair_rate_local_bounds,
    Wheel.width_tendsto_atTop.eventually_ge_atTop 1,eventually_ge_atTop (16:ℕ)] with X hf hL hwidth hX
  intro H z M hM hMX θ
  let L:=Real.log X
  let N:=6*H+1
  let δ:=η*(H:ℝ)/L^(A+3)
  let f:ℕ→ℝ:=lambdaWeight-Wheel.weight z
  let g:ℕ→ℂ:=fun n=>(weight n:ℂ)
  have hL1 : 1≤L:=hL.1
  have hLp:0<L:=zero_lt_one.trans_le hL1
  have hHr : 0<(H:ℝ) := by exact_mod_cast hwidth
  have hgeo:2*H≤X:=Wheel.twice_width_le hX
  have hNX : N≤X^2:= by dsimp [N];nlinarith
  have hN : (N:ℝ)≤7*H := by exact_mod_cast (show N≤7*H by dsimp [N];omega)
  have hlogN : Real.log N≤2*L := by
    have hp:0<(N:ℝ):=by dsimp [N];positivity
    have h:=Real.log_le_log hp (by exact_mod_cast hNX : (N:ℝ)≤(X:ℝ)^2)
    simpa only [Real.log_pow, Nat.cast_ofNat,L] using h
  have cost : 21+10*Real.log N ≤ 41*L := by linarith only [hlogN,hL1]
  have freq (k:Cyc H) : ‖ZMod.dft (smallC H (fun n=>(f n:ℂ))) k‖≤δ := by
    have fe : smallC H (fun n=>(f n:ℂ)) = fun x:Cyc H=>(small H f x:ℂ) := by
      funext x; unfold smallC small;split_ifs <;> simp
    rw [fe]
    apply (le_div_iff₀ (pow_pos hLp _)).mpr
    rw [mul_comm _ (L^_)]
    exact (div_le_iff₀ hHr).mp (hf k)
  have prime (x:Cyc H) : ‖largeC H M (halfTwist θ g) x‖≤2*L := by
    have hx:=x.val_lt
    change x.val<6*H+1 at hx
    obtain ⟨h0,hu⟩:=weight_bounds (by omega:5≤X) (show M-2*H+x.val≤5*X by omega)
    dsimp only [largeC];rw [norm_halfTwist];simp only [g,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]; exact hu
  have cyclic:=fun k:Cyc H=>center_character_bound (smallC H (fun n=>(f n:ℂ)))
    (largeC H M (halfTwist θ g)) (largeC H M (halfTwist θ g)) k freq prime prime
  have win:=center_phase_lift H M (hgeo.trans hM) (fun n=>(f n:ℂ)) g g θ cyclic
  have win' :
      ‖∑ m∈Ioc M (M+H),cis (θ*m)*(triple f weight weight H m:ℂ)‖ ≤
        (21+10*Real.log N)*(δ*(N:ℝ)*(2*L)^2) := by
    simpa only [triple,Complex.ofReal_sum,Complex.ofReal_mul,g] using win
  refine (mul_le_mul_of_nonneg_left win' (pow_nonneg hLp.le A)).trans ?_
  have hd:0≤δ:=by dsimp [δ];positivity
  have b:(21+10*Real.log N)*(δ*(N:ℝ)*(2*L)^2) ≤ (41*L)*(δ*(7*H)*(2*L)^2) := by
    apply (mul_le_mul_of_nonneg_right cost (by positivity)).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN hd) (sq_nonneg _)) (by positivity)
  apply (mul_le_mul_of_nonneg_left b (pow_nonneg hLp.le A)).trans_eq
  dsimp only [δ,η];rw [pow_add];field_simp [hLp.ne'];ring

end PrimeHalfGap.Dispersion.Geometry
end

/- AffinePeriodicCompletion.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.FourierEnergy
open PhaseTransfer

theorem affine_periodic_l1 {P : ℕ} [NeZero P] (I : Finset ℕ)
    (f : ℕ → ℂ) (g : ZMod P → ℂ) (u v : ZMod P) (γ : ℝ) {D : ℝ}
    (hD : ∀ θ : ℝ, ‖∑ n ∈ I, cis (θ*n)*f n‖ ≤ D) :
    ‖∑ n ∈ I, g (u*(n:ZMod P)+v)*cis (γ*n)*f n‖ ≤
      ((∑ k : ZMod P, ‖ZMod.dft g k‖)/(P:ℝ))*D := by
  let χ := ZMod.stdAddChar (N:=P)
  have inv (x:ZMod P) : (P:ℂ)*g x = ∑ k : ZMod P,ZMod.dft g k*χ (k*x) := by
    have h := congrFun (ZMod.dft_dft g) (-x)
    rw [ZMod.dft_apply] at h
    simpa only [neg_neg,Pi.smul_apply,smul_eq_mul,mul_neg,χ,mul_comm (ZMod.dft g _)] using h.symm
  let B (k:ZMod P) := ∑ n ∈ I, cis ((2*Real.pi*(k*u).val/P+γ)*n)*f n
  have hB (k:ZMod P) : ‖B k‖ ≤ D := hD _
  have he : (P:ℂ)*(∑ n ∈ I, g (u*(n:ZMod P)+v)*cis (γ*n)*f n) =
      ∑ k : ZMod P,(ZMod.dft g k*χ (k*v))*B k := by
    rw [mul_sum]
    simp_rw [B,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    have ht (k:ZMod P) : cis ((2*Real.pi*(k*u).val/P+γ)*n) = cis (γ*n)*χ ((k*u)*(n:ZMod P)) := by
      simpa only [ZMod.natCast_zmod_val,χ] using Wheel.Rough.cis_rational_detuning P (k*u).val n γ
    simp_rw [ht]
    rw [←mul_assoc,←mul_assoc,inv,sum_mul,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [mul_add,←mul_assoc k u,AddChar.map_add_eq_mul]
    ring
  have hP : (0:ℝ)<P := Nat.cast_pos.mpr (NeZero.pos P)
  apply (mul_le_mul_iff_right₀ hP).mp
  calc
    _ = ‖(P:ℂ)*(∑ n ∈ I, g (u*(n:ZMod P)+v)*cis (γ*n)*f n)‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = _ := congrArg norm he
    _ ≤ ∑ k : ZMod P, ‖(ZMod.dft g k*χ (k*v))*B k‖ := norm_sum_le _ _
    _ ≤ ∑ k : ZMod P, ‖ZMod.dft g k‖*D := by
      apply sum_le_sum
      intro k _
      simp only [norm_mul,AddChar.norm_apply,mul_one]
      exact mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
    _ = _ := by rw [←sum_mul];field_simp

theorem residue_indicator_l1 {q : ℕ} [NeZero q] (r:ZMod q) :
    (∑ k : ZMod q,‖ZMod.dft (fun x:ZMod q => if x=r then (1:ℂ) else 0) k‖)/(q:ℝ) = 1 := by
  have one (k:ZMod q) : ‖ZMod.dft (fun x:ZMod q => if x=r then (1:ℂ) else 0) k‖=1 := by
    rw [ZMod.dft_apply]
    simp [smul_eq_mul, mul_ite, AddChar.norm_apply]
  simp only [one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne q))

theorem one_residue_preserves_bound {q : ℕ} [NeZero q] (I:Finset ℕ)
    (f:ℕ→ℂ) (r:ZMod q) {D:ℝ} (hD : ∀ θ : ℝ, ‖∑ n ∈ I, cis (θ*n)*f n‖ ≤ D)
    (γ : ℝ) :
    ‖∑ n ∈ I.filter (fun n:ℕ => (n:ZMod q)=r),cis (γ*n)*f n‖ ≤ D := by
  let g (x:ZMod q) := if x=r then (1:ℂ) else 0
  have hb := affine_periodic_l1 I f g 1 0 γ hD
  rw [show ((∑ k,‖ZMod.dft g k‖)/(q:ℝ))=1 from residue_indicator_l1 r,one_mul] at hb
  rw [sum_filter]
  simpa only [g,one_mul,add_zero,ite_mul,zero_mul] using hb

theorem affine_periodic_residue_l1 {P q:ℕ} [NeZero P] [NeZero q] (I:Finset ℕ)
    (f:ℕ→ℂ) (g:ZMod P→ℂ) (u v:ZMod P) (r:ZMod q) (γ:ℝ) {D:ℝ}
    (hD : ∀ θ : ℝ, ‖∑ n ∈ I,cis (θ*n)*f n‖ ≤ D) :
    ‖∑ n ∈ I.filter (fun n:ℕ => (n:ZMod q)=r),g (u*(n:ZMod P)+v)*cis (γ*n)*f n‖ ≤
      ((∑ k : ZMod P,‖ZMod.dft g k‖)/(P:ℝ))*D :=
  affine_periodic_l1 _ f g u v γ (one_residue_preserves_bound I f r hD)

end PrimeHalfGap.FourierEnergy
end

/- FourPrimeSpectrum.  -/
section
open Finset
namespace PrimeHalfGap.Dispersion
open PhaseTransfer

def Rep (b : ℝ) (g : ℕ → ℂ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℂ) (a : Fin k → ℝ),
    (∀ n : ℕ, g n = ∑ j, c j * cis (a j*n)) ∧ ∑ j, ‖c j‖ ≤ b

theorem rep_of_fintype {ι : Type*} [Fintype ι] {b : ℝ} {g : ℕ → ℂ}
    (c : ι → ℂ) (a : ι → ℝ) (he : ∀ n : ℕ, g n = ∑ j, c j*cis (a j*n))
    (hb : ∑ j, ‖c j‖ ≤ b) : Rep b g := by
  classical
  let t := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, c ∘ t, a ∘ t, ?_, ?_⟩
  · intro n; rw [he n]; exact (t.sum_comp (fun j => c j * cis (a j*n))).symm
  · exact (t.sum_comp (fun j => ‖c j‖)).le.trans hb

theorem Rep.to_finset {b : ℝ} {g : ℕ→ℂ} (h : Rep b g) :
    ∃ (J : Finset ℕ) (c : ℕ→ℂ) (a : ℕ→ℝ),
      (∀ n : ℕ, g n = ∑ j ∈ J, c j*cis (a j*n)) ∧ (∑ j ∈ J, ‖c j‖) ≤ b := by
  obtain ⟨k,c,a,he,hb⟩ := h
  refine ⟨(univ : Finset (Fin k)).map Fin.valEmbedding,
    fun j => if hj : j<k then c ⟨j,hj⟩ else 0,
    fun j => if hj : j<k then a ⟨j,hj⟩ else 0,?_,?_⟩
  · intro n; rw [sum_map]; simpa using he n
  · rw [sum_map]; simpa using hb

theorem Rep.mono {b b' : ℝ} {f : ℕ→ℂ} (h : Rep b f) (hle : b≤b') : Rep b' f := by
  obtain ⟨k,c,a,he,hb⟩:=h
  exact ⟨k,c,a,he,hb.trans hle⟩

theorem rep_const (z : ℂ) : Rep ‖z‖ (fun _ => z) := by
  apply rep_of_fintype (ι:=Unit) (fun _ => z) (fun _ => 0)
  · intro n; simp [cis]
  · simp

theorem Rep.add {b t : ℝ} {f g : ℕ→ℂ} (hf : Rep b f) (hg : Rep t g) :
    Rep (b+t) (fun n => f n + g n) := by
  classical
  obtain ⟨k,c,a,he,hb⟩ := hf
  obtain ⟨l,v,u,hd,ht⟩ := hg
  apply rep_of_fintype (Sum.elim c v) (Sum.elim a u)
  · intro n; simp [Fintype.sum_sum_type, he n, hd n]
  · simpa [Fintype.sum_sum_type] using add_le_add hb ht

theorem Rep.mul {b t : ℝ} {f g : ℕ→ℂ} (hf : Rep b f) (hg : Rep t g) :
    Rep (b*t) (fun n => f n * g n) := by
  classical
  obtain ⟨k,c,a,he,hb⟩ := hf
  obtain ⟨l,v,u,hd,ht⟩ := hg
  apply rep_of_fintype (fun j : Fin k × Fin l => c j.1 * v j.2) (fun j => a j.1 + u j.2)
  · intro n
    rw [he n,hd n,Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [add_mul, cis_add]; ring
  · rw [Fintype.sum_prod_type]
    simp_rw [norm_mul,←mul_sum]
    rw [← sum_mul]
    exact mul_le_mul hb ht (sum_nonneg (fun i _=>norm_nonneg (v i)))
      ((sum_nonneg (fun i _=> norm_nonneg (c i))).trans hb)

theorem Rep.scale {b : ℝ} {f : ℕ→ℂ} (h : Rep b f) (t : ℝ) (ht : 0≤t) :
    Rep (t*b) (fun n => (t:ℂ)*f n) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] using (rep_const (t:ℂ)).mul h

theorem rep_finset_prod {ι : Type*} (S : Finset ι) (B : ι → ℝ) (f : ι → ℕ → ℂ)
    (h : ∀ i ∈ S, Rep (B i) (f i)) :
    Rep (∏ i ∈ S, B i) (fun n => ∏ i ∈ S, f i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rep_const 1
  | @insert i S hi ih =>
    have hx := h i (mem_insert_self ..)
    have hrest := ih (fun j hj => h j (mem_insert_of_mem hj))
    simpa only [prod_insert hi] using hx.mul hrest

theorem rep_residue {q : ℕ} [NeZero q] (r : ZMod q) :
    Rep 1 (fun n : ℕ => if (n:ZMod q)=r then (1:ℂ) else 0) := by
  classical
  let g (x:ZMod q) : ℂ := if x=r then 1 else 0
  let χ := ZMod.stdAddChar (N:=q)
  have inv (x : ZMod q) : (q:ℂ)*g x = ∑ k : ZMod q, ZMod.dft g k*χ (k*x) := by
    have h := congrFun (ZMod.dft_dft g) (-x)
    rw [ZMod.dft_apply] at h
    simpa only [neg_neg,Pi.smul_apply,smul_eq_mul,mul_neg,χ,mul_comm (ZMod.dft g _)] using h.symm
  have hz : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  apply rep_of_fintype (fun k : ZMod q => ZMod.dft g k / (q:ℂ)) (fun k => 2*Real.pi*k.val/q)
  · intro n
    have ht (k:ZMod q) : cis ((2*Real.pi*k.val/q)*n) = χ (k*(n:ZMod q)) := by
      simpa [cis, χ] using Wheel.Rough.cis_rational_detuning q k.val n 0
    change g _ = _
    simp_rw [ht, div_mul_eq_mul_div₀, ←sum_div]
    exact (eq_div_iff hz).mpr (by rw [mul_comm, inv])
  · simp only [norm_div, Complex.norm_natCast, ←sum_div]
    exact (FourierEnergy.residue_indicator_l1 r).le

end PrimeHalfGap.Dispersion
end

/- FourPrimeDispersion.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion
open PhaseTransfer SmallInput MovingScale

noncomputable def kernel (M H d e : ℕ) : ℝ :=
  ∑ m ∈ centers M H, (weight (m-d)*weight (m+d))*(weight (m-e)*weight (m+e))

theorem gram_identity (M H : ℕ) (f : ℕ → ℝ) :
    meanSquare M H (triple f weight weight H) =
      ∑ e ∈ Ioc H (2*H), f e * ∑ d ∈ Ioc H (2*H), f d*kernel M H d e := by
  unfold meanSquare triple kernel
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro e _
  rw [sum_comm]
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro m _
  ring

noncomputable def model (J : Finset ℕ) (c : ℕ → ℂ) (a : ℕ → ℝ) (d : ℕ) : ℝ :=
  (∑ j ∈ J, c j * cis (a j*d)).re

private theorem row_bound (I J : Finset ℕ) (c : ℕ → ℂ) (a : ℕ → ℝ) (f : ℕ → ℝ)
    {b : ℝ} (h : ∀ x : ℝ, ‖∑ d ∈ I, cis (x*d)*(f d:ℂ)‖ ≤ b) :
    |∑ d ∈ I, f d * model J c a d| ≤ (∑ j ∈ J, ‖c j‖)*b := by
  have id : (∑ j ∈ J, c j * ∑ d ∈ I, cis (a j*d)*(f d:ℂ)).re =
      ∑ d ∈ I, f d * model J c a d := by
    simp_rw [mul_sum]
    rw [sum_comm,Complex.re_sum]
    apply sum_congr rfl; intro d _
    unfold model
    simp only [Complex.re_sum, mul_sum]
    apply sum_congr rfl; intro j _
    rw [←mul_assoc,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  rw [←id]
  calc
    _ ≤ _ := Complex.abs_re_le_norm _
    _ ≤ ∑ j ∈ J, ‖c j * ∑ d ∈ I, cis (a j*d)*(f d:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, ‖c j‖*b := by
      apply sum_le_sum; intro j _; rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
    _ = _ := (sum_mul ..).symm

theorem four_prime_finite (M H : ℕ) (f : ℕ → ℝ) (J : ℕ → Finset ℕ)
    (c : ℕ → ℕ → ℂ) (a : ℕ → ℕ → ℝ) {L b A : ℝ} (hL : 0≤L) (hb : 0≤b)
    (hf : ∀ d ∈ Ioc H (2*H), |f d|≤L)
    (hfreq : ∀ x : ℝ, ‖∑ d ∈ Ioc H (2*H), cis (x*d)*(f d:ℂ)‖ ≤ b)
    (hm : ∀ e ∈ Ioc H (2*H), (∑ j ∈ J e, ‖c e j‖)≤A) :
    meanSquare M H (triple f weight weight H) ≤
      H*L*(A*b)+ L^2*∑ e ∈ Ioc H (2*H), ∑ d ∈ Ioc H (2*H),
        |kernel M H d e-model (J e) (c e) (a e) d| := by
  let I := Ioc H (2*H)
  let E e d := kernel M H d e-model (J e) (c e) (a e) d
  have hr (e : ℕ) (he:e∈I) : f e*(∑ d ∈ I, f d*kernel M H d e) ≤
      L*(A*b) + L^2*∑ d ∈ I, |E e d| := by
    have split : (∑ d ∈ I, f d*kernel M H d e) =
        (∑ d ∈ I, f d*model (J e) (c e) (a e) d) + ∑ d ∈ I, f d*E e d := by
      rw [←sum_add_distrib]; apply sum_congr rfl; intro d _; dsimp [E]; ring
    have tr : |∑ d ∈ I, f d*model (J e) (c e) (a e) d| ≤ A*b :=
      (row_bound I (J e) (c e) (a e) f hfreq).trans (mul_le_mul_of_nonneg_right (hm e he) hb)
    have e₁ : |∑ d ∈ I, f d*E e d| ≤ L*∑ d ∈ I, |E e d| := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      rw [mul_sum]; apply sum_le_sum; intro d hd; rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hf d hd) (abs_nonneg _)
    rw [split,mul_add]
    apply add_le_add
    · apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (hf e he) tr (abs_nonneg _) hL
    · calc
        _ ≤ |f e * ∑ d ∈ I, f d*E e d| := le_abs_self _
        _ = _ := abs_mul .. 
        _ ≤ L*(L*∑ d ∈ I, |E e d|) := mul_le_mul (hf e he) e₁ (abs_nonneg _) hL
        _ = _ := by ring
  rw [gram_identity]
  refine (sum_le_sum hr).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hc : I.card = H := by simp only [I,Nat.card_Ioc]; omega
  rw [hc,←mul_sum]
  dsimp only [E,I]; ring

end PrimeHalfGap.Dispersion
end

/- FourPrimeDispersionGoal.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion
open PhaseTransfer SmallInput MovingScale

def FourPrimeApproximation : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, let H := width X; let L := Real.log X
    ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      ∃ (J : ℕ → Finset ℕ) (c : ℕ → ℕ → ℂ) (a : ℕ → ℕ → ℝ),
        (∀ e ∈ Ioc H (2*H), (∑ j ∈ J e, ‖c e j‖) ≤ H*L^5) ∧
        L^2 * ∑ e ∈ Ioc H (2*H), ∑ d ∈ Ioc H (2*H),
          |kernel M H d e - model (J e) (c e) (a e) d| ≤ η*(H:ℝ)^3

theorem lambda_discrepancy_of_four_prime (hK : FourPrimeApproximation) :
    globalSmall (fun X _ => triple (lambdaWeight-Wheel.weight (cutoff 192 X))
      weight weight (width X)) := by
  intro ε hε
  let η := ε/2
  have hη : 0<η := by dsimp only [η]; positivity
  filter_upwards [hK η hη, all_real_linear_saving 6 (by decide) hη,
    pair_rate_local_bounds, eventually_ge_atTop (16:ℕ),
    Wheel.width_tendsto_atTop.eventually_ge_atTop 1] with X hk hsmall hl hX hwidth
  intro M hM hMX
  let H := width X
  let L := Real.log X
  let z := cutoff 192 X
  let f := lambdaWeight-Wheel.weight z
  have hL : 0<L := zero_lt_one.trans_le hl.1
  have hH : 0<(H:ℝ) := by exact_mod_cast hwidth
  have hgeo := Wheel.twice_width_le hX
  obtain ⟨J,c,a,mass,err⟩ := hk M hM hMX
  have hf (d : ℕ) (hd : d ∈ Ioc H (2*H)) : |f d| ≤ L := by
    have hlo : d ≤ X := (mem_Ioc.mp hd).2.trans hgeo
    have hdpos : 0<(d:ℝ) := by exact_mod_cast (show 0<d by have := (mem_Ioc.mp hd).1;omega)
    have hp₀ : 0≤lambdaWeight d := ArithmeticFunction.vonMangoldt_nonneg
    have hp₁ : lambdaWeight d ≤ L := ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hdpos (by exact_mod_cast hlo))
    have hw₀ : 0≤Wheel.weight z d := by
      unfold Wheel.weight; split_ifs; exacts [Wheel.Rough.normalizer_nonneg _, le_rfl]
    have hw₁ : Wheel.weight z d ≤ L :=
      (le_abs_self _).trans <| (Wheel.abs_weight_le z d).trans_eq
        (abs_of_nonneg (Wheel.Rough.normalizer_nonneg _)) |>.trans hl.2.2.2.2.1
    change |lambdaWeight d-Wheel.weight z d|≤L
    rw [abs_le];constructor <;> linarith
  have hfreq (x : ℝ) : ‖∑ d ∈ Ioc H (2*H), cis (x*d)*(f d:ℂ)‖ ≤ η*H/L^6 := by
    apply (le_div_iff₀ (pow_pos hL 6)).mpr
    rw [mul_comm _ (L^6)]
    apply (div_le_iff₀ hH).mp
    simpa only [two_mul, f, Pi.sub_apply] using hsmall H H x le_rfl (by omega)
  have b := four_prime_finite M H f J c a hL.le (by positivity) hf hfreq mass
  refine b.trans ?_
  have eq : (H:ℝ)*L*((H:ℝ)*L^5*(η*H/L^6)) = η*(H:ℝ)^3 := by
    field_simp [hL.ne']
  rw [eq]
  change L^2* _ ≤ η * (H:ℝ)^3 at err
  linarith only [err, show η*(H:ℝ)^3+η*(H:ℝ)^3=ε*(H:ℝ)^3 by dsimp [η]; ring]

theorem frozen_of_four_prime (hK : FourPrimeApproximation) :
    ∀ ε : ℝ, 0<ε → ∃ X₀ : ℕ, 10≤X₀ ∧ ∀ X ≥ X₀, ∀ M : ℕ, X≤M → M≤2*X →
      variance X M (width X) ≤ ε*(width X:ℝ)^3 := by
  have hsmall : globalSmall (smallGapDiscrepancy 192) := by
    apply (global_change (e:=fun X _ m => triple lambdaWeight weight weight (width X) m -
        triple weight weight weight (width X) m)
      (g:=fun X _ => triple (lambdaWeight-Wheel.weight (cutoff 192 X)) weight weight (width X))
      ?_ prime_powers_small).2 (lambda_discrepancy_of_four_prime hK)
    intro X M m
    right
    unfold smallGapDiscrepancy triple
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
    ring
  exact (frozen_iff_shifted_pairs (by decide : 1≤192) hsmall).2 shifted_prime_pairs_proved

end PrimeHalfGap.Dispersion
end

/- FourPrimeEulerApproximation.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion

abbrev RealRep (b : ℝ) (f : ℕ → ℝ) := Rep b (fun n => (f n : ℂ))

private theorem realConst (t : ℝ) (ht : 0≤t) : RealRep t (fun _ => t) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] using rep_const (t:ℂ)

private theorem realAdd {b B : ℝ} {f g : ℕ → ℝ} (h : RealRep b f) (k : RealRep B g) :
    RealRep (b+B) (fun n => f n + g n) := by
  simpa only [RealRep, Complex.ofReal_add] using h.add k

private theorem realMul {b B : ℝ} {f g : ℕ → ℝ} (h : RealRep b f) (k : RealRep B g) :
    RealRep (b*B) (fun n => f n * g n) := by
  simpa only [RealRep, Complex.ofReal_mul] using h.mul k

private theorem realScale {b : ℝ} {f : ℕ → ℝ} (h : RealRep b f) (s : ℝ) (hs : 0≤ s) :
    RealRep (s*b) (fun n => s * f n) := realMul (realConst s hs) h

private theorem realMask {p:ℕ} [NeZero p] (r : ZMod p) : RealRep 1 (residueMask p r) := by
  simpa only [RealRep,residueMask,apply_ite,Complex.ofReal_one,Complex.ofReal_zero] using rep_residue r

theorem local_density_spectrum {p : ℕ} [Fact p.Prime] (hp:5≤p) (e : ℕ) :
    RealRep ((1-1/(p:ℝ))⁻¹^5) (fun d => localDensity p d e) := by
  let s : ℝ := (1-1/(p:ℝ))⁻¹^4
  have hs : 0≤ s := by dsimp [s];positivity
  have h5 : (5:ℝ)≤p := by exact_mod_cast hp
  have hp₀ : 0<(p:ℝ) := by linarith
  have h₄ : 0≤1-4/(p:ℝ) := by rw [sub_nonneg,div_le_one hp₀];linarith
  have h₃ : 0≤1-3/(p:ℝ) := by rw [sub_nonneg,div_le_one hp₀];linarith
  have hmask (a:ℝ) (ha:0≤a) (r : ZMod p) :
      RealRep a (fun n => a * residueMask p r n) := by simpa only [mul_one] using realScale (realMask r) a ha
  by_cases he : (e:ZMod p)=0
  · have row := realScale (realAdd (realConst _ h₃) (hmask (2/p) (by positivity) 0)) s hs
    have bound : s*((1-3/(p:ℝ))+2/p) ≤ (1-1/(p:ℝ))⁻¹^5 := by
      apply le_trans _ (local_mass_bound hp)
      apply mul_le_mul_of_nonneg_left _ hs
      field_simp; linarith
    convert row.mono bound using 1
    funext n; rw [local_density_formula hp,if_pos he]
  · have row := realScale (realAdd (realAdd (realAdd (realConst _ h₄)
          (hmask (1/p) (by positivity) 0)) (hmask (2/p) (by positivity) (e:ZMod p)))
          (hmask (2/p) (by positivity) (-(e:ZMod p)))) s hs
    convert row.mono (local_mass_bound hp) using 1
    funext n; rw [local_density_formula hp,if_neg he]

theorem predicted_spectrum {z : ℕ} (hz : 5≤z) (H e : ℕ) :
    RealRep ((H:ℝ) * Wheel.normalizer z ^ 5) (fun d => predicted z H d e) := by
  have hs (p : ℕ) (hp : p∈rowPrimes z) := (mem_filter.mp hp).2
  let B (p : ℕ) := (1-1/(p:ℝ))⁻¹
  have prod := rep_finset_prod (rowPrimes z) (fun p => B p^5)
    (fun p d => (localDensity p d e:ℂ)) (fun p hp => by
      letI : Fact p.Prime := ⟨hs p hp⟩
      exact local_density_spectrum (mem_Icc.mp (mem_filter.mp hp).1).1 e)
  have prod' : RealRep ((∏ p ∈ rowPrimes z,B p)^5)
      (fun d => ∏ p ∈ rowPrimes z,localDensity p d e) := by
    simpa only [RealRep,Complex.ofReal_prod,prod_pow] using prod
  have hm : RealRep 2 coprimeMask := by
    change RealRep 2 (fun n => residueMask 6 1 n + residueMask 6 5 n)
    simpa only [one_add_one_eq_two] using realAdd (realMask (1:ZMod 6)) (realMask (5:ZMod 6))
  let t := (H:ℝ)/6*81*(if e.Coprime 6 then (1:ℝ) else 0)
  have ht : 0≤t := by dsimp [t];split_ifs <;> positivity
  have ht' : t ≤ (H:ℝ)/6*81 := by dsimp [t];split_ifs <;> simp <;> positivity
  have hP : 0 ≤ ∏ p ∈ rowPrimes z, B p := by
    apply prod_nonneg;intro p hp;dsimp [B]; apply inv_nonneg.mpr
    have h₅ : (5:ℝ)≤p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    rw [sub_nonneg,div_le_one (by linarith)];linarith
  apply (realMul (realScale hm t ht) prod').mono
  rw [row_primes_normalizer hz,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (by norm_num : (0:ℝ)≤2)) (pow_nonneg hP _))
  dsimp only [B]
  nlinarith only [mul_nonneg (by positivity : 0 ≤ (H:ℝ)) (pow_nonneg hP 5)]

theorem frozen_of_four_shift_remainder (z : ℕ → ℕ)
    (hz : ∀ᶠ X:ℕ in atTop, 5≤z X ∧ Wheel.normalizer (z X)≤Real.log X)
    (hfour : ∀ η : ℝ, 0<η → ∀ᶠ X:ℕ in atTop, let H:=width X
      ∀ M : ℕ, X≤M → M≤2*X → (Real.log X)^2 *
        ∑ e ∈ Ioc H (2*H), ∑ d ∈ Ioc H (2*H),
          |kernel M H d e-predicted (z X) H d e| ≤ η*(H:ℝ)^3) :
    ∀ ε : ℝ, 0<ε → ∃ X₀ : ℕ, 10≤X₀ ∧ ∀ X ≥ X₀, ∀ M : ℕ, X≤M → M≤2*X →
      variance X M (width X) ≤ ε*(width X:ℝ)^3 := by
  apply frozen_of_four_prime
  intro η hη
  filter_upwards [hz,hfour η hη] with X hZ herr
  intro H L M hM hM'
  classical
  have row (e:ℕ) := (predicted_spectrum hZ.1 H e).to_finset
  choose J c a hrow hmass using row
  refine ⟨J,c,a,fun e _ => (hmass e).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Wheel.Rough.normalizer_nonneg _) hZ.2 _) (Nat.cast_nonneg H)
  have heq (e d : ℕ) : model (J e) (c e) (a e) d = predicted (z X) H d e := by
    simpa only [model,Complex.ofReal_re] using (congrArg Complex.re (hrow e d)).symm
  simpa only [heq] using herr M hM hM'

end PrimeHalfGap.Dispersion
end

/- FourPrimeCenterSpectrum.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion

private theorem centerFactor {p:ℕ} [Fact p.Prime] (hp:5≤p) :
    RealRep ((1-1/(p:ℝ))⁻¹^2) (fun m => HalfGapEuler.factor p m) := by
  have hp' : (5:ℝ)≤p := by exact_mod_cast hp
  have hpos : (0:ℝ)<p := by linarith
  have hw : 0<1-1/(p:ℝ) := by rw [sub_pos,div_lt_one hpos];linarith
  let b := (1-3/(p:ℝ))/(1-1/(p:ℝ))^3
  let c := (2/(p:ℝ))/(1-1/(p:ℝ))^3
  have hb : 0≤b := by apply div_nonneg _ (pow_nonneg hw.le _);rw [sub_nonneg,div_le_one hpos];linarith
  have hc : 0≤c := by apply div_nonneg _ (pow_nonneg hw.le _);positivity
  have const : Rep b (fun _ => (b:ℂ)) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb] using rep_const (b:ℂ)
  have eq : b+c=(1-1/(p:ℝ))⁻¹^2 := by
    have reduce (t:ℝ) (ht:t≠0) : t/t^3=t⁻¹^2 := by field_simp
    dsimp only [b,c]
    rw [←add_div,show (1-3/(p:ℝ))+2/(p:ℝ)=1-1/(p:ℝ) by ring, reduce _ hw.ne']
  have hrow := const.add ((rep_residue (0:ZMod p)).scale c hc)
  rw [mul_one,eq] at hrow
  convert hrow using 1
  funext m
  simp only [ZMod.natCast_eq_zero_iff]
  by_cases hm : p∣m
  · simp only [HalfGapEuler.factor,hm,ite_true,mul_one]
    rw [←Complex.ofReal_add]
    congr 1
    dsimp only [b,c]
    rw [←add_div]
    congr 1
    ring
  · simp only [HalfGapEuler.factor,hm,ite_false,mul_zero,add_zero]; rfl

theorem center_spectrum {X:ℕ} (hX:5≤X) :
    RealRep (Wheel.normalizer X^2) (localModel X) := by
  let B (p : ℕ) := (1-1/(p:ℝ))⁻¹
  have prod := rep_finset_prod (rowPrimes X) (fun p => B p^2)
    (fun p m => (HalfGapEuler.factor p m:ℂ)) (fun p hp => by
      letI : Fact p.Prime := ⟨(mem_filter.mp hp).2⟩
      exact centerFactor (mem_Icc.mp (mem_filter.mp hp).1).1)
  have h := prod.scale 9 (by norm_num)
  rw [prod_pow] at h
  rw [row_primes_normalizer hX,mul_pow]
  simpa only [RealRep,B,localModel,HalfGapEuler.factor,Complex.ofReal_mul,Complex.ofReal_prod,
    rowPrimes,show (3:ℝ)^2=9 by norm_num] using h

theorem restricted_center_spectrum {X:ℕ} (hX:5≤X) :
    RealRep (Wheel.normalizer X^2) (fun m => if 6∣m then localModel X m else 0) := by
  have rep := (center_spectrum hX).mul (rep_residue (0:ZMod 6))
  rw [mul_one] at rep
  convert rep using 1; funext m
  simp only [ZMod.natCast_eq_zero_iff];by_cases h:6∣m <;> simp [h]

theorem center_log_budget : ∃ C:ℝ, 0<C ∧ ∀ X:ℕ,
    Wheel.normalizer X^2 ≤ C*(1+Real.log X)^2 := by
  obtain ⟨K,hK,bound⟩ := Wheel.normalizer_log_bound
  exact ⟨K^2, pow_pos hK _, fun X => (pow_le_pow_left₀ (Wheel.Rough.normalizer_nonneg X) (bound X) 2).trans_eq (mul_pow ..)⟩

end PrimeHalfGap.Dispersion
end

/- FourPrimeTensorWeightedFirstMoment.  -/
section
open Finset Filter HalfGapFour.Window
namespace PrimeHalfGap.Dispersion.Geometry
open SmallInput MovingScale PhaseTransfer

theorem weighted_linear_family (I:Finset ℕ) (F:ℕ→ℝ) (g:ℕ→ℝ) {b η:ℝ}
    (h : RealRep b g) (hη:0≤η)
    (hF:∀ a:ℝ, ‖∑ m∈I,cis (a*m)*(F m:ℂ)‖≤η) :
    |∑ m∈I,g m*F m| ≤ b*η := by
  obtain ⟨k,c,a,rep,budget⟩ := h
  let V (j:Fin k) := ∑ m∈I,cis (a j*m)*(F m:ℂ)
  have id : (↑(∑ m∈I,g m*F m):ℂ)=∑ j:Fin k,c j*V j := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul,rep, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    dsimp only [V]; rw [mul_sum];apply sum_congr rfl;intro m _;ring
  have hn := congrArg norm id
  rw [Complex.norm_real,Real.norm_eq_abs] at hn
  rw [hn]
  calc
    _ ≤ ∑ j:Fin k,‖c j*V j‖ := norm_sum_le _ _
    _ ≤ ∑ j:Fin k,‖c j‖*η := by
      apply sum_le_sum;intro j _;rw [norm_mul];exact mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)
    _ ≤ _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right budget hη

theorem restricted_singular_first_moment (F : ℕ→ℕ→ℝ)
    (hF:∀ η:ℝ, 0<η → ∀ᶠ X:ℕ in atTop, ∀ M:ℕ, X≤M → M≤2*X → ∀ θ:ℝ, (Real.log X)^2 *
      ‖∑ m∈Ioc M (M+width X),cis (θ*m)*(F X m:ℂ)‖≤η*(width X:ℝ)^2) :
    ∀ ε:ℝ, 0<ε → ∀ᶠ X:ℕ in atTop, ∀ M:ℕ, X≤M → M≤2*X →
      |∑ m∈PrimeHalfGap.centers M (width X), localModel X m*F X m| ≤ ε*(width X:ℝ)^2 := by
  obtain ⟨C,hC,hbudget⟩:=center_log_budget
  intro ε hε
  let η:=ε/(4*C)
  have hη:0<η := by dsimp [η];positivity
  filter_upwards [hF η hη,pair_rate_local_bounds,eventually_ge_atTop (5:ℕ)] with X hfreq hLh hX
  intro M hM hMX
  let H:=width X
  let L:=Real.log X
  have hL:1≤L:=hLh.1
  have hp:0<L:=zero_lt_one.trans_le hL
  have hb : Wheel.normalizer X^2≤4*C*L^2 := by
    apply (hbudget X).trans
    calc
      _ ≤ C*(2*L)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by dsimp [L] at hL ⊢; linarith) 2) hC.le
      _ = _ := by ring
  let T:=η*(H:ℝ)^2/L^2
  have hT : 0≤T := by dsimp [T];positivity
  have hh:=weighted_linear_family (Ioc M (M+H)) (F X)
    (fun m=>if 6∣m then localModel X m else 0) (restricted_center_spectrum hX) hT (fun θ=>by
      apply (le_div_iff₀ (pow_pos hp 2)).mpr;rw [mul_comm _ (L^2)]
      exact hfreq M hM hMX θ)
  have same : (∑ m∈PrimeHalfGap.centers M H,localModel X m*F X m)=
      ∑ m∈Ioc M (M+H),(if 6∣m then localModel X m else 0)*F X m := by
    unfold PrimeHalfGap.centers;rw [sum_filter];simp only [ite_mul,zero_mul]
  change |∑ m∈PrimeHalfGap.centers M H,localModel X m*F X m|≤_
  rw [same]
  refine hh.trans ((mul_le_mul_of_nonneg_right hb hT).trans_eq ?_)
  dsimp [T,η,H];field_simp [hp.ne',hC.ne']

theorem center_singular_lambda_first_moment (ε:ℝ) (hε:0<ε) :
    ∀ᶠ X:ℕ in atTop, ∀ M:ℕ, X≤M → M≤2*X →
      |∑ m∈PrimeHalfGap.centers M (width X),localModel X m *
        triple (lambdaWeight-Wheel.weight (cutoff 192 X)) weight weight (width X) m| ≤
        ε*(width X:ℝ)^2 :=
  restricted_singular_first_moment _ (fun η hη => center_linear_lambda_first_moment 2 (by decide) hη) ε hε

end PrimeHalfGap.Dispersion.Geometry
end

/- WeightedProgression.  -/
section
open Finset ArithmeticFunction

namespace PrimeHalfGap.Progression

noncomputable def thetaWeight (q a n : ℕ) : ℝ :=
  if n % q = a % q ∧ n.Prime then Real.log n else 0

noncomputable def thetaPrefix (q a x : ℕ) : ℝ :=
  ∑ n ∈ range (x+1), thetaWeight q a n

private noncomputable def psiPrefix (q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), vonMangoldt n

private noncomputable def gap (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n

private theorem gap_sum (x : ℕ) : ∑ n ∈ range (x+1), gap n = Chebyshev.psi x - Chebyshev.theta x := by
  have he : range (x+1) = insert 0 (Ioc 0 x) := by ext n; simp
  rw [he, sum_insert (by simp), Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    Finset.sum_filter]
  simp only [gap, Nat.not_prime_zero, ite_false, ArithmeticFunction.map_zero, zero_add, ite_not]

private theorem psi_sub_theta (q a x : ℕ) :
    0 ≤ psiPrefix q a x - thetaPrefix q a x ∧
      psiPrefix q a x - thetaPrefix q a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  unfold psiPrefix thetaPrefix
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib, ← gap_sum]
  constructor
  · apply Finset.sum_nonneg
    intro n _
    by_cases hr : n % q = a % q <;> by_cases hp : n.Prime <;>
      simp [thetaWeight, hr, hp, vonMangoldt_apply_prime, vonMangoldt_nonneg]
  · apply Finset.sum_le_sum
    intro n _
    by_cases hr : n % q = a % q <;> by_cases hp : n.Prime <;>
      simp [thetaWeight, gap, hr, hp, vonMangoldt_apply_prime, vonMangoldt_nonneg]

private noncomputable def envelope (q x : ℕ) : ℝ :=
  Real.sqrt x * (1 + Real.log (2 * (q : ℝ) * x))^2

private theorem envelope_mono {q x y : ℕ} (hq : 0 < q) (hx : 2 ≤ x) (hxy : x ≤ y) :
    envelope q x ≤ envelope q y := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hq
  have hx' : 2 ≤ (x : ℝ) := by exact_mod_cast hx
  have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hn : 1 ≤ 2*(q:ℝ)*x := by nlinarith [mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
  have hl := Real.log_nonneg hn
  unfold envelope
  gcongr

theorem theta_prefix_error :
    ∃ C : ℝ, 0 < C ∧ ∀ q a x : ℕ, 0 < q → a.Coprime q → 2 ≤ x →
      |thetaPrefix q a x - (x:ℝ)/q.totient| ≤ C * Real.sqrt x * (1 + Real.log (2*(q:ℝ)*x))^2 := by
  obtain ⟨K,hK,h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨K+2, by linarith, ?_⟩
  intro q a x hq hcop hx
  have hs := h q a x hq hcop hx
  change |psiPrefix q a x - _| ≤ _ at hs
  have ⟨hn,hg⟩ := psi_sub_theta q a x
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  have hlogdom : (x : ℝ) ≤ 2*(q:ℝ)*x := by
    nlinarith [mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
  have hlog : 0 ≤ Real.log (2*(q:ℝ)*x) := Real.log_nonneg (by linarith)
  have hlog' := Real.log_le_log (by linarith : 0 < (x:ℝ)) hlogdom
  have hg' := hg.trans (Chebyshev.psi_sub_theta_le (by linarith : (1:ℝ) ≤ x))
  have hd : |thetaPrefix q a x - psiPrefix q a x| ≤ 2 * Real.sqrt x * Real.log x := by
    rwa [abs_sub_comm, abs_of_nonneg hn]
  calc
    _ ≤ |thetaPrefix q a x - psiPrefix q a x| + |psiPrefix q a x - (x:ℝ)/q.totient| :=
      abs_sub_le _ _ _
    _ ≤ (2 * Real.sqrt x) * (1+Real.log (2*(q:ℝ)*x))^2 +
          (K * Real.sqrt x) * (1+Real.log (2*(q:ℝ)*x))^2 := by
      apply add_le_add
      · apply hd.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (Real.log (2*(q:ℝ)*x))]
      · apply hs.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = _ := by ring

theorem prime_log_progression_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ q a l u : ℕ, 0 < q → a.Coprime q → 2 ≤ l → l ≤ u →
      |(∑ n ∈ (Ioc l u).filter (fun n : ℕ => n % q = a % q ∧ n.Prime), Real.log n) -
        ((u:ℝ) - l) / q.totient| ≤ C * Real.sqrt u * (1 + Real.log (2*(q:ℝ)*u))^2 := by
  obtain ⟨K,hK,h⟩ := theta_prefix_error
  refine ⟨2*K, by positivity, ?_⟩
  intro q a l u hq ha hl hlu
  have hu := h q a u hq ha (hl.trans hlu)
  have hL := h q a l hq ha hl
  have he := envelope_mono hq hl hlu
  have hs : (∑ n ∈ (Ioc l u).filter (fun n : ℕ => n % q = a % q ∧ n.Prime), Real.log n) =
      thetaPrefix q a u - thetaPrefix q a l := by
    rw [Finset.sum_filter, ← Finset.Ico_add_one_add_one_eq_Ioc, thetaPrefix, thetaPrefix]
    exact Finset.sum_Ico_eq_sub (thetaWeight q a) (by omega)
  rw [hs, sub_div, show thetaPrefix q a u - thetaPrefix q a l -
    ((u:ℝ) / q.totient - l / q.totient) =
    (thetaPrefix q a u - (u:ℝ) / q.totient) - (thetaPrefix q a l - (l:ℝ) / q.totient) by ring]
  calc
    _ ≤ |thetaPrefix q a u - (u:ℝ)/q.totient| + |thetaPrefix q a l - (l:ℝ)/q.totient| :=
      abs_sub _ _
    _ ≤ K * envelope q u + K * envelope q l := by simpa only [envelope, mul_assoc] using add_le_add hu hL
    _ ≤ K * envelope q u + K * envelope q u := by gcongr
    _ = _ := by unfold envelope; ring

end PrimeHalfGap.Progression
end
