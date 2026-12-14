import Conjectures.Goldbach.FctCube15.QTheta
import Conjectures.Goldbach.FctCube15.QRoots
import Conjectures.Goldbach.FctCube15.QPlace
import Conjectures.Goldbach.FctCube15.QParity
import Conjectures.Goldbach.FctCube15.QPID

namespace FctCube15.Quintic
open NumberField Polynomial Algebra

section
variable {L Γ : Type*} [Field L] [Algebra K L] [Algebra ℚ L]
  [IsScalarTower ℚ K L] [IsAlgClosed L] [LinearOrderedCommGroupWithZero Γ]

omit [Algebra ℚ L] [IsScalarTower ℚ K L] [IsAlgClosed L] in
private theorem good_coeff (v : Valuation L Γ) (h2 : v 2 = 1) (h5 : v 5 = 1) :
    v (algebraMap K L theta + 5) = 1 := by
  have h : v (algebraMap K L a) = 1 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : (5:ℕ) ≠ 0)).mp
    rw [← map_pow,← map_pow,a_relation,map_ofNat,h2,one_pow]
  rw [theta,map_sub,map_ofNat,sub_add_cancel,map_div₀,map_neg,map_ofNat,map_pow,
    map_div₀,Valuation.map_neg,h5,map_pow,h,one_pow,div_one]

private theorem good_square (v : Valuation L Γ) (h2 : v 2 = 1) (h5 : v 5 = 1)
    {U V : ℚ[X]} (hu : U.Monic) (hd : U.natDegree = 2) (he : U ∣ V^2+CD.A*V-X^5) :
    ∃ r : K, v (algebraMap K L (aeval theta U)) = v (algebraMap K L r)^2 := by
  obtain ⟨d,e,x,y,hde,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨f,hf⟩,hx,hy⟩ :=
    pair_roots (L:=L) theta theta_aeval hu hd he
  have ht := good_coeff v h2 h5
  have h4 : v 4 = 1 := by rw [show (4:L)=2*2 by norm_num,map_mul,h2,one_mul]
  have h20 : v 20 = 1 := by rw [show (20:L)=4*5 by norm_num,map_mul,h4,h5,one_mul]
  have h40 : v 40 = 1 := by rw [show (40:L)=2*20 by norm_num,map_mul,h2,h20,one_mul]
  have h := parity v h4 (by rw [map_mul,h20,ht,one_mul])
    (by rw [map_mul,map_pow,h40,ht,one_pow,one_mul])
    (by rw [map_mul,map_pow,h40,ht,one_pow,one_mul])
    (by rw [map_mul,map_pow,h20,ht,one_pow,one_mul]) hx hy
  rw [← hde]
  rcases h with h|h|h|h|h|h
  · exact ⟨c,by rwa [hc]⟩
  · exact ⟨c/(aeval theta U)^2,by rwa [map_div₀,map_pow,hc,←hde,map_div₀,map_pow]⟩
  · exact ⟨c/a^2,by rwa [map_div₀,map_pow,hc,ha,map_div₀,map_pow]⟩
  · exact ⟨f,by rwa [hf]⟩
  · exact ⟨b/a^2,by rwa [map_div₀,map_pow,hb,ha,map_div₀,map_pow]⟩
  · exact ⟨1,by rw [map_one,map_one,one_pow,h]⟩
end

theorem even_good {U V : ℚ[X]} (hu : U.Monic) (hd : U.natDegree = 2)
    (he : U ∣ V^2+CD.A*V-X^5) {b : K} {y p : 𝓞 K} (hy : y ≠ 0)
    (hy' : (y:K)=b^2*aeval theta U) (hp : Prime p) (h2 : ¬ p ∣ 2) (h5 : ¬ p ∣ 5) :
    Even (multiplicity p y) := by
  let _ := quintic_pid
  let L := AlgebraicClosure K
  let f := (algebraMap K L).comp (algebraMap (𝓞 K) K)
  have hf : Function.Injective f :=
    (algebraMap K L).injective.comp (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨B,hB,hpB⟩ := place f hf hp
  have h2' := val_one hp hB hpB h2
  have h5' := val_one hp hB hpB h5
  rw [map_ofNat] at h2' h5'
  obtain ⟨r,hr⟩ := good_square B.valuation h2' h5' hu hd he
  obtain ⟨m,n,hn,hmn⟩ := IsFractionRing.div_surjective (𝓞 K) (b*r)
  apply val_power_even hp hf hB hpB (a:=m) hy (nonZeroDivisors.ne_zero hn)
  change B.valuation (algebraMap K L (y:K)) = _
  rw [hy',map_mul,map_pow,map_mul,map_pow,hr,← mul_pow,←map_mul,←map_mul,←hmn,map_div₀,map_div₀]
  rfl

end FctCube15.Quintic
