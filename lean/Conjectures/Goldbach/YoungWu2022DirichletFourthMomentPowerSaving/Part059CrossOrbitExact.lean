import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part057CrossGrid

-- CrossOrbitExact
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

set_option maxHeartbeats 750000 in
private theorem ordered {h k:ℕ} {H K:ℝ} (hp:0<H) (kp:0<K) (sep:2*K≤H)
    (a:hurwitzOrbitWindow ((h:ℝ)/H)≠0) (b:hurwitzOrbitWindow ((k:ℝ)/K)≠0):k<h:=by
  have v:=(lt_div_iff₀ hp).mp (hurwitz_orbit_window_support a).1
  have u:=(div_lt_iff₀ kp).mp (hurwitz_orbit_window_support b).2
  exact Nat.cast_lt.mp (show (k:ℝ)<h by linarith)

set_option maxHeartbeats 750000 in
private theorem reorder (S:Finset ℕ) (f:ℕ→ℕ→ℕ→ℕ→ℂ):
    (∑h∈S,∑k∈S,∑j∈S,∑l∈S,f k l h j)=∑k∈S,∑l∈S,∑h∈S,∑j∈S,f k l h j:=by
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  conv_lhs => arg 2;ext h;rw [sum_comm]
  rw [sum_comm]

set_option maxHeartbeats 750000 in
private theorem sampled (p:ℕ) [Fact p.Prime] {H K V U:ℝ} (hp:0<H) (kp:0<K) (vp:0<V) (up:0<U)
    (kh:2*K≤H) (uv:2*U≤V) (s w z:Bool):
    let X:=hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
    hurwitzCrossActualWindow p H K V U s w z=
      ∑u∈X,∑v∈X,hurwitzUnequalKernel (hurwitzHeckeSignedUnit p s) u.2 u.1 v.1 v.2*
        (hurwitzOrbitCoefficient p H K w false u*hurwitzOrbitCoefficient p U V z true v):=by
  intro X
  let g (k l h j:ℕ):ℂ:=
    if h.Coprime k then
      if j.Coprime l then hurwitzUnequalKernel (hurwitzHeckeSignedUnit p s) k h j l*
        (hurwitzOrbitCoefficient p H K w false (h,k)*hurwitzOrbitCoefficient p U V z true (j,l))
      else 0
    else 0
  apply Eq.trans _ ((reorder (Ioc 0 (p-1)) g).symm.trans ?_)
  · simp only [hurwitzCrossActualWindow,hurwitzCrossWindowSum,HurwitzCrossBox.value,HurwitzCrossBox.whole]
    apply sum_congr rfl;intro k _
    apply sum_congr rfl;intro l _
    apply sum_congr rfl;intro h _
    apply sum_congr rfl;intro j _
    simp only [g,hurwitzOrbitCoefficient,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_mul]
    by_cases a:hurwitzOrbitWindow ((h:ℝ)/H)=0
    · simp [a]
    by_cases b:hurwitzOrbitWindow ((k:ℝ)/K)=0
    · simp [b]
    by_cases c:hurwitzOrbitWindow ((l:ℝ)/V)=0
    · simp [c]
    by_cases d:hurwitzOrbitWindow ((j:ℝ)/U)=0
    · simp [d]
    rw [hurwitz_cross_long_point _ (ordered hp kp kh a b),hurwitzCrossLongTest]
    have jl:=ordered vp up uv c d
    simp only [jl,and_true,show hurwitzModularSign p s=hurwitzHeckeSignedUnit p s from rfl]
    split_ifs <;> first | solve | ring | grind
  · simp only [X,hurwitzHeckePrimitiveBox,sum_filter,sum_product,ite_sum_zero,g]

set_option maxHeartbeats 750000 in
theorem hurwitz_cross_orbit_exact (p:ℕ) [Fact p.Prime] {H K V U:ℝ}
    (hp:0<H) (kp:0<K) (vp:0<V) (up:0<U) (kh:2*K≤H) (uv:2*U≤V) (w z:Bool):
    let X:=hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
    hurwitzCrossActualWindow p H K V U (w.xor z) w z-hurwitzOrbitCell p H K V U w z=
      (((p:ℂ)-1)⁻¹-(p:ℂ)⁻¹)*
        ((∑u∈X,hurwitzOrbitCoefficient p H K w false u)*(∑v∈X,hurwitzOrbitCoefficient p U V z true v)):=by
  intro X
  rw [sampled p hp kp vp up kh uv,hurwitzOrbitCell]
  rw [sum_mul_sum]
  simp only [X,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl;intro x _
  apply sum_congr rfl;intro y _
  unfold hurwitzUnequalKernel hurwitzFkmKernel
  ring

end YoungWu
end

-- CrossOrbit
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu


set_option maxHeartbeats 700000 in
private theorem mass {p:ℕ} (pp:0<p) {H K:ℝ} (hp:0<H) (kp:0<K) (kh:2*K≤H) (w:Bool):
    (∑x∈hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1),‖hurwitzOrbitCoefficient p H K w false x‖)≤
        ∑u∈hurwitzModularFrame p,hurwitzModularNorm p w u:=by
  let X:=hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
  let S:=X.filter (fun x=>x.2<x.1)
  have sub:S⊆hurwitzModularFrame p:=by
    rintro ⟨h,k⟩ hs
    obtain ⟨hx,a⟩:=mem_filter.mp hs
    obtain ⟨m,c⟩:=mem_filter.mp hx
    obtain ⟨hh,kk⟩:=mem_product.mp m
    obtain ⟨_,hb⟩:=mem_Ioc.mp hh
    obtain ⟨k0,kb⟩:=mem_Ioc.mp kk
    exact hurwitz_modular_frame_mem.mpr ⟨k0,by omega,a,hb.trans
      ((Nat.sub_le _ _).trans (by rw [sq];exact Nat.le_mul_of_pos_right _ pp)),c⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (show ∀a∈hurwitzModularFrame p,a∉S→0≤hurwitzModularNorm p w a from fun _ _ _=>norm_nonneg _))
  unfold S
  rw [sum_filter]
  apply sum_le_sum;rintro ⟨h,k⟩ _
  simp only [hurwitzOrbitCoefficient,Bool.false_eq_true,ite_false]
  by_cases a:hurwitzOrbitWindow ((h:ℝ)/H)=0
  · simp only [a,mul_zero,Complex.ofReal_zero,zero_mul,norm_zero]
    split
    · exact norm_nonneg _
    · exact le_rfl
  by_cases b:hurwitzOrbitWindow ((k:ℝ)/K)=0
  · simp only [b,zero_mul,Complex.ofReal_zero,norm_zero]
    split
    · exact norm_nonneg _
    · exact le_rfl
  rw [ite_eq_left (ordered hp kp kh a b),norm_mul,Complex.norm_real]
  obtain ⟨a0,a1⟩:=hurwitz_orbit_window_bounds ((h:ℝ)/H)
  obtain ⟨b0,b1⟩:=hurwitz_orbit_window_bounds ((k:ℝ)/K)
  rw [Real.norm_of_nonneg (mul_nonneg b0 a0)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul b1 a1 a0 zero_le_one).trans_eq (one_mul _))

set_option maxHeartbeats 700000 in
private theorem twin (p:ℕ) (V U:ℝ) (z:Bool):
    (∑x∈hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1),‖hurwitzOrbitCoefficient p U V z true x‖)=
    ∑x∈hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1),‖hurwitzOrbitCoefficient p V U z false x‖:=by
  simp only [hurwitzHeckePrimitiveBox,sum_filter,sum_product]
  rw [sum_comm]
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro j _
  simp only [hurwitzOrbitCoefficient,@Nat.coprime_comm j l,Bool.false_eq_true,ite_true,ite_false,
    norm_mul,Complex.norm_conj,mul_comm j l,mul_comm (hurwitzOrbitWindow ((l:ℝ)/V))]

set_option maxHeartbeats 700000 in
private theorem change_center {p:ℕ} [Fact p.Prime]:
    ‖((p:ℂ)-1)⁻¹-(p:ℂ)⁻¹‖≤2/(p:ℝ)^2:=by
  have p2:2≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).two_le
  have pp:0<(p:ℝ):=by linarith
  have pm:0<(p:ℝ)-1:=by linarith
  have pn:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  have mn:(p:ℂ)-1≠0:=sub_ne_zero.mpr (by exact_mod_cast (Fact.out:p.Prime).ne_one)
  have e:((p:ℂ)-1)⁻¹-(p:ℂ)⁻¹=((p:ℂ)*((p:ℂ)-1))⁻¹:=by field_simp;ring
  have q:‖(p:ℂ)-1‖=(p:ℝ)-1:=by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg pm.le]
  rw [e,norm_inv,norm_mul,q,Complex.norm_natCast,←one_div]
  apply (div_le_div_iff₀ (mul_pos pp pm) (by positivity)).mpr
  nlinarith

set_option maxHeartbeats 700000 in
theorem hurwitz_cross_orbit_density:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {H K V U:ℝ},0<H→0<K→0<V→0<U→2*K≤H→2*U≤V→∀w z:Bool,
    ‖hurwitzCrossActualWindow p H K V U (w.xor z) w z-hurwitzOrbitCell p H K V U w z‖≤
      C*(p:ℝ)^(-(1/2):ℝ):=by
  obtain ⟨C,c0,M⟩:=hurwitz_modular_tail_mass (ε:=1/4) (by norm_num)
  refine ⟨2*C^2,by positivity,?_⟩
  intro p _ H K V U hp kp vp up kh uv w z
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  let D:=C*sqrt p*(p:ℝ)^(1/4:ℝ)
  let X:=hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
  have d0:0≤D:=by dsimp only [D];positivity
  have a:‖∑x∈X,hurwitzOrbitCoefficient p H K w false x‖≤D:=
    (norm_sum_le ..).trans ((mass pp hp kp kh w).trans (M pp w).1)
  have b:‖∑x∈X,hurwitzOrbitCoefficient p U V z true x‖≤D:=
    (norm_sum_le ..).trans ((twin p V U z).le.trans ((mass pp vp up uv z).trans (M pp z).1))
  rw [hurwitz_cross_orbit_exact p hp kp vp up kh uv,norm_mul,norm_mul]
  apply (mul_le_mul change_center (mul_le_mul a b (norm_nonneg _) d0) (by positivity) (by positivity)).trans_eq
  rw [←sq D]
  dsimp only [D]
  rw [mul_pow,mul_pow,sq_sqrt pr.le,←rpow_mul_natCast pr.le,
    show (-(1/2):ℝ)=(1/4)*(↑(2:ℕ):ℝ)-1 by norm_num,rpow_sub pr,rpow_one]
  field_simp

set_option maxHeartbeats 700000 in
theorem hurwitz_cross_orbit_error {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {H K V U:ℝ},0<H→0<K→0<V→0<U→2*K≤H→2*U≤V→∀w z:Bool,
    ‖hurwitzCrossActualWindow p H K V U (w.xor z) w z-hurwitzOrbitCell p H K V U w z‖≤
      C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨C,c0,E⟩:=hurwitz_cross_orbit_density
  refine ⟨C,c0,?_⟩
  intro p _ H K V U hp kp vp up kh uv w z
  exact (E p hp kp vp up kh uv w z).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out:p.Prime).one_le) (by linarith)) c0)

end YoungWu
end
