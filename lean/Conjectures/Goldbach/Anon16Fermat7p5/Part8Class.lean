import Conjectures.Goldbach.Anon16Fermat7p5.Part2Reduction

noncomputable section
namespace Fermat75.CClass
open Polynomial QuadraticAlgebra
open scoped nonZeroDivisors

variable {p : K[X]}

theorem domain (hp : p.natDegree = 5) : IsDomain (Coord p) := by
  have hn (x : Coord p) (hx : x.norm = 0) : x = 0 := by
    simp only [norm_def,zero_mul,add_zero,sub_eq_zero,mul_assoc,← sq] at hx
    by_cases hi : x.im = 0
    · rw [hi, zero_pow (by decide : 2 ≠ 0),mul_zero] at hx
      exact QuadraticAlgebra.ext (sq_eq_zero_iff.mp hx) hi
    have h0 : p ≠ 0 := by intro h; simp [h] at hp
    have hd := congrArg natDegree hx
    rw [natDegree_mul h0 (pow_ne_zero _ hi),natDegree_pow,natDegree_pow,hp] at hd
    omega
  have : NoZeroDivisors (Coord p) := ⟨fun {x y} h => by
    have he := congrArg QuadraticAlgebra.norm h
    rw [map_mul,QuadraticAlgebra.norm_zero] at he
    exact (mul_eq_zero.mp he).imp (hn _) (hn _)⟩
  exact NoZeroDivisors.to_isDomain _

open IsFractionRing in
private theorem square_den {F : Type} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F]
    (hs : Squarefree p) (z : F) (h : ∃ a, algebraMap K[X] F a = algebraMap K[X] F p * z^2) :
    ∃ b, algebraMap K[X] F b = z := by
  obtain ⟨a,ha⟩ := h
  apply isInteger_of_isUnit_den
  apply hs
  rw [← sq]
  apply (num_den_reduced K[X] z).symm.pow.dvd_of_dvd_mul_right (z := (num K[X] z)^2)
  refine ⟨a, ?_⟩
  apply IsFractionRing.injective K[X] F
  simp only [map_mul,map_pow,ha,← (num_mul_den_eq_num_iff_eq (A := K[X])).mpr (rfl : z = z)]
  ring

abbrev QF := FractionRing K[X]
abbrev L (p : K[X]) := QuadraticAlgebra QF (algebraMap K[X] QF p) (algebraMap K[X] QF 0)

set_option maxHeartbeats 800000 in
theorem dedekind (hp : p.natDegree = 5) (hs : Squarefree p) : IsDedekindDomain (Coord p) := by
  have := domain hp
  let : Algebra (Coord p) (L p) := QuadraticAlgebra.algebra QF p 0
  have : IsLocalization (Algebra.algebraMapSubmonoid (Coord p) K[X]⁰) (L p) :=
    (Algebra.isLocalization_iff_isPushout _ QF).mpr (QuadraticAlgebra.isPushout QF p 0).symm
  have : IsFractionRing (Coord p) (L p) := by
    refine IsLocalization.of_le (Algebra.algebraMapSubmonoid (Coord p) K[X]⁰) _ ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact QuadraticAlgebra.algebraMap_mem_nonZeroDivisors_iff.mpr hx
    · intro x hx
      rw [isUnit_iff_norm_isUnit,algebraMap_eq_mapRingHom,norm_mapRingHom,isUnit_iff_ne_zero]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (norm_mem_nonZeroDivisors_iff.mpr hx)
  refine (isDedekindDomain_iff _ (L p)).mpr ⟨inferInstance,IsNoetherianRing.of_finite K[X] _,
    Ring.DimensionLEOne.of_isIntegral K[X] _,?_⟩
  intro z hz
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := QuadraticAlgebra.isIntegral_iff.mp
    (show IsIntegral K[X] z from isIntegral_trans _ hz)
  simp only [trace_def,map_zero,zero_mul,add_zero] at hu
  simp only [norm_def,map_zero,zero_mul,add_zero] at hv
  let w := C (2⁻¹:K)*u
  have hw : algebraMap K[X] QF w = z.re := by
    have h2 : (2:K[X])*C (2⁻¹:K) = 1 := by rw [← map_ofNat C 2,← map_mul]; norm_num
    apply mul_left_cancel₀ (by norm_num : (2:QF) ≠ 0)
    rw [← hu, ← map_ofNat (algebraMap K[X] QF) 2,← map_mul]
    simp only [w,← mul_assoc,h2,one_mul]
  obtain ⟨b,hb⟩ := square_den hs z.im ⟨w^2-v,by rw [map_sub,map_pow,hw,hv]; ring⟩
  exact ⟨⟨w,b⟩,QuadraticAlgebra.ext hw hb⟩

theorem quintic_sqfree (a : K) : Squarefree (1 + C a * X^5) := by
  apply Separable.squarefree
  rw [separable_def]
  refine ⟨1,-C (5⁻¹:K)*X,?_⟩
  have h : C (5⁻¹:K)*5 = 1 := by rw [← map_ofNat C 5,← map_mul]; norm_num
  simp [map_ofNat]
  linear_combination -C a * X^5 * h

section
variable [IsDedekindDomain (Coord p)]

open scoped Classical in
def cl (I : Ideal (Coord p)) : Additive (ClassGroup (Coord p)) :=
  if h : I = 0 then 0 else
    Additive.ofMul (ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero h⟩)

theorem cl_mul {I J : Ideal (Coord p)} (hi : I ≠ 0) (hj : J ≠ 0) :
    cl (I*J) = cl I + cl J := by
  unfold cl
  rw [dite_eq_right (mul_ne_zero hi hj),dite_eq_right hi,dite_eq_right hj]
  let i : (Ideal (Coord p))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  let j : (Ideal (Coord p))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hj⟩
  change Additive.ofMul (ClassGroup.mk0 (i*j)) = _
  rw [map_mul]
  rfl

theorem cl_eq {I : Ideal (Coord p)} : cl I = 0 ↔ I.IsPrincipal := by
  unfold cl
  split
  · subst I
    simp
    exact ⟨0,Ideal.span_singleton_eq_bot.mpr rfl |>.symm⟩
  · exact ClassGroup.mk0_eq_one_iff _

theorem cl_pow {I : Ideal (Coord p)} (hi : I ≠ 0) (m : ℕ) :
    cl (I^m) = m • cl I := by
  induction m with
  | zero => rw [pow_zero,zero_smul,cl_eq]; exact ⟨1,show (1 : Ideal (Coord p)) = Ideal.span {1} from by simp⟩
  | succ m ih => rw [pow_succ,cl_mul (pow_ne_zero _ hi) hi,ih,add_nsmul,one_smul]

def proj (p : K[X]) [IsDedekindDomain (Coord p)] :
    Jac p →+ Additive (ClassGroup (Coord p)) :=
  QuotientAddGroup.lift (relations p) (FreeAbelianGroup.lift cl) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro D (⟨I,J,hI,hJ,rfl⟩ | ⟨a,rfl⟩)
    · change I ≠ 0 at hI
      change J ≠ 0 at hJ
      rw [SetLike.mem_coe,AddMonoidHom.mem_ker,map_sub,map_sub]
      simp only [FreeAbelianGroup.lift_apply_of,cl_mul hI hJ]
      abel
    · rw [SetLike.mem_coe,AddMonoidHom.mem_ker,FreeAbelianGroup.lift_apply_of,cl_eq]
      exact ⟨a,rfl⟩)

end

def pt (p : K[X]) (u v : K) : Ideal (Coord p) := Ideal.span {⟨X-C u,0⟩,⟨-C v,1⟩}

theorem proj_pt [IsDedekindDomain (Coord p)] (u v : K) :
    proj p (abel p u v) = cl (pt p u v) := by
  exact FreeAbelianGroup.lift_apply_of cl _

theorem pt_ne (p : K[X]) (u v : K) : pt p u v ≠ 0 := by
  intro h
  have he : (⟨X-C u,0⟩ : Coord p) ∈ pt p u v := Ideal.subset_span (by simp)
  rw [h] at he
  have he' := congrArg QuadraticAlgebra.re (show (⟨X-C u,0⟩ : Coord p) = 0 from he)
  exact X_sub_C_ne_zero u he'

theorem pt_mul {u v : K} (hv : v ≠ 0) (h : v^2 = p.eval u) :
    pt p u v * pt p u (-v) = Ideal.span {algebraMap K[X] (Coord p) (X-C u)} := by
  let x := algebraMap K[X] (Coord p) (X-C u)
  let y : Coord p := ⟨-C v,1⟩
  let z : Coord p := ⟨-C (-v),1⟩
  change Ideal.span {x,y} * Ideal.span {x,z} = Ideal.span {x}
  rw [Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (rfl|rfl|rfl|he)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left ..)
    · rw [Set.mem_singleton_iff] at he
      rw [he,SetLike.mem_coe,Ideal.mem_span_singleton]
      obtain ⟨r,hr⟩ := (dvd_iff_isRoot (a := u) (p := p-C (v^2))).mpr (by simp [IsRoot,h])
      refine ⟨algebraMap K[X] (Coord p) r,?_⟩
      unfold x y z
      rw [← map_mul,← hr]
      ext <;> simp [sq]; ring
  · rw [Ideal.span_singleton_le_iff_mem]
    let I : Ideal (Coord p) := Ideal.span {x*x,x*z,y*x,y*z}
    have hm : x*z - y*x ∈ I :=
      I.sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have he : x*z-y*x = algebraMap K[X] (Coord p) (C (2*v))*x := by
      unfold z y
      rw [mul_comm x, ← sub_mul]
      congr 1
      apply QuadraticAlgebra.ext <;> simp [map_ofNat]; ring
    rw [he] at hm
    exact (I.unit_mul_mem_iff_mem (((isUnit_iff_ne_zero.mpr (mul_ne_zero
      (by norm_num : (2:K) ≠ 0) hv)).map C).map _)).mp hm

section
variable [IsDedekindDomain (Coord p)]

theorem signed {u v : K} (hv : v ≠ 0) (h : v^2 = p.eval u) (a : ℤ) :
    ∃ w : K, (w = v ∨ w = -v) ∧ a • cl (pt p u v) = a.natAbs • cl (pt p u w) := by
  have hz : cl (pt p u (-v)) = -cl (pt p u v) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← cl_mul (pt_ne _ _ _) (pt_ne _ _ _),mul_comm,pt_mul hv h,cl_eq]
    exact ⟨_,rfl⟩
  cases a with
  | ofNat n => exact ⟨v,Or.inl rfl,by simp⟩
  | negSucc n => exact ⟨-v,Or.inr rfl,by simp [hz]⟩

theorem principal {x y z w : K} (hy : y ≠ 0) (hw : w ≠ 0)
    (h : y^2 = p.eval x) (g : w^2 = p.eval z)
    (hr : Dependent (abel p x y) (abel p z w)) :
    ∃ u v : K, (u = y ∨ u = -y) ∧ (v = w ∨ v = -w) ∧
    ∃ m n : ℕ, 2 ≤ m+n ∧ ∃ f : Coord p,
    pt p x u ^ (2*m) * pt p z v ^ (2*n) = Ideal.span {f} := by
  obtain ⟨a,b,hab,he⟩ := hr
  have hc := congrArg (proj p) he
  rw [map_add,map_zsmul,map_zsmul,proj_pt,proj_pt,map_zero] at hc
  obtain ⟨u,hu,hu'⟩ := signed hy h a
  obtain ⟨v,hv,hv'⟩ := signed hw g b
  rw [hu',hv'] at hc
  refine ⟨u,v,hu,hv,2*a.natAbs,2*b.natAbs,by omega,?_⟩
  have hm : (pt p x u ^ (2*(2*a.natAbs)) * pt p z v ^ (2*(2*b.natAbs))).IsPrincipal := by
    rw [← cl_eq,cl_mul (pow_ne_zero _ (pt_ne _ _ _)) (pow_ne_zero _ (pt_ne _ _ _)),
      cl_pow (pt_ne _ _ _),cl_pow (pt_ne _ _ _),mul_smul,mul_smul,mul_smul,mul_smul,
      ← smul_add,← smul_add,hc,smul_zero,smul_zero]
  exact hm.principal
end

def line (p : K[X]) (u : K) : Coord p := ⟨-C u,1⟩

theorem point_norm {x u : K} (hu : u ≠ 0) (h : u^2 = p.eval x) :
    pt p x u * Ideal.map (starAlgEquiv (a := p) (b := 0)) (pt p x u) =
    Ideal.span {algebraMap K[X] (Coord p) (X-C x)} := by
  rw [← pt_mul hu h]
  congr 1
  unfold pt
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,starAlgEquiv_apply,starAlgEquiv_apply,
    show star (⟨X-C x,0⟩ : Coord p) = ⟨X-C x,0⟩ by rw [star_mk]; simp,
    show star (⟨-C u,1⟩ : Coord p) = -⟨-C (-u),1⟩ by apply QuadraticAlgebra.ext <;> simp,
    Ideal.span_pair_neg]

theorem assoc {x u z v : K} {m n : ℕ} {g : Coord p}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : u^2 = p.eval x) (k : v^2 = p.eval z)
    (he : pt p x u ^ m * pt p z v ^ n = Ideal.span {g}) :
    Associated ((X-C x)^m*(X-C z)^n) g.norm := by
  let F := starAlgEquiv (a := p) (b := 0)
  have ht := congrArg (fun I => I * Ideal.map F I) he
  dsimp only [F] at ht
  rw [Ideal.map_mul,Ideal.map_pow,Ideal.map_pow,mul_mul_mul_comm,← mul_pow,← mul_pow,
    point_norm hu h,point_norm hv k,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.map_span,Set.image_singleton,starAlgEquiv_apply,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton,← algebraMap_norm_eq_mul_star,← map_pow,← map_pow,
    ← map_mul] at ht
  have base {a b : K[X]} (h : Ideal.span {algebraMap K[X] (Coord p) b} ≤
      Ideal.span {algebraMap K[X] (Coord p) a}) : a ∣ b := by
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton] at h
    obtain ⟨c,hc⟩ := h
    exact ⟨c.re,by simpa using congrArg QuadraticAlgebra.re hc⟩
  exact associated_of_dvd_dvd (base ht.ge) (base ht.le)

theorem pair_of_principal {x u z v : K} {m n : ℕ} {g : Coord p}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : u^2 = p.eval x) (k : v^2 = p.eval z)
    (he : pt p x u ^ m * pt p z v ^ n = Ideal.span {g}) :
    ∃ a b : K[X], a^2 - p*b^2 = ((X-C x)^m*(X-C z)^n)^2 ∧
      ((X-C x)^m*(X-C z)^n)^2 ∣
      a*(line p u^(2*m)*line p v^(2*n)).im - b*(line p u^(2*m)*line p v^(2*n)).re := by
  obtain ⟨s,hs⟩ := assoc hu hv h k he
  let A := g^2 * algebraMap K[X] (Coord p) (↑s⁻¹ : K[X])
  have hA : A.norm = ((X-C x)^m*(X-C z)^n)^2 := by
    unfold A
    rw [map_mul,map_pow,QuadraticAlgebra.norm_algebraMap,← mul_pow,← hs,mul_assoc,Units.mul_inv, mul_one]
  refine ⟨A.re,A.im,?_,?_⟩
  · rw [← hA,norm_def]
    ring
  have hf : line p u^m * line p v^n ∈ Ideal.span {g} := by
    rw [← he]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (by simp [line])) _)
      (Ideal.pow_mem_pow (Ideal.subset_span (by simp [line])) _)
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hf
  have ht : line p u^(2*m) * line p v^(2*n) =
      A * (algebraMap K[X] (Coord p) (s:K[X])*c^2) := by
    rw [mul_comm 2 m,mul_comm 2 n,pow_mul,pow_mul,← mul_pow,hc,mul_pow]
    unfold A
    rw [mul_assoc,← mul_assoc (algebraMap _ _ _),← map_mul,Units.inv_mul,map_one,one_mul]
  let b := algebraMap K[X] (Coord p) (s:K[X])*c^2
  refine ⟨b.im,?_⟩
  rw [ht,← hA]
  change A.re*(A*b).im - A.im*(A*b).re = A.norm*b.im
  simp only [norm_def,re_mul,im_mul]
  ring

end Fermat75.CClass
end
