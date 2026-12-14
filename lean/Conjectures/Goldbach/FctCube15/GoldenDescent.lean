import Conjectures.Goldbach.FctCube15.GoldenMod
import Conjectures.Goldbach.FctCube15.GoldenSigns
import Conjectures.Goldbach.FctCube15.GoldenClass
import Conjectures.Goldbach.FctCube15.GoldenThree

namespace FctCube15.Golden

private theorem red_ne {x : R} (h : red 2 x ≠ 0) : x≠0 := by
  intro e
  rw [e,map_zero] at h
  contradiction

private theorem classes {x d : R} (h : P x d) (h0 : red 2 x≠0) (h1 : red 2 (x+A*d^2)≠0)
    (h2 : red 2 (x+B*d^2)≠0) : K x ∧ K (x+A*d^2) ∧ K (x+B*d^2) := by
  exact squareclasses h (mt (red2_zero _).mpr h0) (mt (red2_zero _).mpr h1) (mt (red2_zero _).mpr h2)

private theorem terminal {x d : R} (h : P x d) (hx : red 2 x=red 2 phi) (hd : red 2 d=1) :
    False := by
  have h0 : red 2 x≠0 := by rw [hx]; decide +kernel
  have h1 : red 2 (x+A*d^2)≠0 := by rw [map_add,map_mul,map_pow,hx,hd]; decide +kernel
  have h2 : red 2 (x+B*d^2)≠0 := by rw [map_add,map_mul,map_pow,hx,hd]; decide +kernel
  obtain ⟨k0,k1,_⟩ := classes h h0 h1 h2
  obtain ⟨m0,m1⟩ := mod_term h hx hd k0 k1
  obtain ⟨s0,s1⟩ := signs_term h (red_ne h0) (red_ne h1) (red_ne h2) m0 m1
  exact no_three (red_ne h0) (red_ne (hd ▸ one_ne_zero)) s0 s1

private theorem square_point {x d : R} (h : P x (2*d)) (hx : red 2 x=1)
    (hd : red 2 d=0 ∨ red 2 d=1) :
    IsSquare x ∧ IsSquare (x+A*(2*d)^2) ∧ IsSquare (x+B*(2*d)^2) := by
  have h0 : red 2 x≠0 := by rw [hx]; exact one_ne_zero
  have h1 : red 2 (x+A*(2*d)^2)≠0 := by
    rw [map_add,map_mul,map_pow,map_mul,hx, show red 2 2=0 by decide +kernel,zero_mul]
    decide +kernel
  have h2 : red 2 (x+B*(2*d)^2)≠0 := by
    rw [map_add,map_mul,map_pow,map_mul,hx, show red 2 2=0 by decide +kernel,zero_mul]
    decide +kernel
  obtain ⟨k0,k1,k2⟩ := classes h h0 h1 h2
  obtain ⟨m0,m1,m2⟩ := mod_main h hx hd k0 k1 k2
  exact signs_main h (red_ne h0) (red_ne h1) (red_ne h2) m0 m1 m2

private theorem square_reduction {u : R} (hu : red 2 (u^2)=1) : red 2 u=1 := by
  rw [map_pow] at hu
  rcases he : red 2 u with ⟨a,b⟩
  rw [he] at hu
  exact (by decide +kernel : ∀ a b : ZMod 2, (⟨a,b⟩:Rn 2)^2=1 → (⟨a,b⟩:Rn 2)=1) a b hu

private theorem half_term {u d r : R} (hu : red 2 u=1) (hr : red 2 r=1)
    (hd : red 2 d=0 ∨ red 2 d=1) (hh : IsSquare (u^2+r*(2*d)^2)) :
    ∃ l : R, l*(u+l)=r*d^2 ∧ red 2 l=red 2 d*red 2 phi := by
  let _ := domain
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hh
  have hv' : red 2 v=1 := by
    apply square_reduction
    rw [←hv,map_add,map_pow,map_mul,map_pow,map_mul,hu,hr,show red 2 2=0 by decide +kernel,zero_mul]
    decide +kernel
  obtain ⟨l,hl⟩ := (red2_zero (v-u)).mp (by rw [map_sub,hu,hv',sub_self])
  have he : l*(u+l)=r*d^2 := by
    rw [show v=u+2*l by linear_combination hl] at hv
    apply mul_left_cancel₀ (show (4:R) ≠ 0 by norm_num)
    linear_combination -hv
  have hmod := congrArg (red 2) he
  simp only [map_mul,map_add,map_pow,hu,hr,one_mul] at hmod
  have hr' : red 2 l=red 2 d*red 2 phi ∨ -1-red 2 l=red 2 d*red 2 phi := by
    rcases hf : red 2 l with ⟨a,b⟩
    rw [hf] at hmod
    rcases hd with hd|hd <;> rw [hd] at hmod ⊢
    · exact (by decide +kernel : ∀ a b : ZMod 2, let e := (⟨a,b⟩:Rn 2)
        e*(1+e)=0^2 → e=0*red 2 phi ∨ -1-e=0*red 2 phi) a b hmod
    · exact (by decide +kernel : ∀ a b : ZMod 2, let e := (⟨a,b⟩:Rn 2)
        e*(1+e)=1^2 → e=1*red 2 phi ∨ -1-e=1*red 2 phi) a b hmod
  rcases hr' with h|h
  · exact ⟨l,he,h⟩
  · exact ⟨-u-l,by linear_combination he,by rw [map_sub,map_neg,hu,h]⟩

private theorem halve {x d : R} (h : P x (2*d)) (hx : red 2 x=1)
    (hd : red 2 d=0 ∨ red 2 d=1) :
    ∃ y : R, P y d ∧ (red 2 d=0 → red 2 y=1) ∧ (red 2 d=1 → red 2 y=red 2 phi) := by
  obtain ⟨a,b,c⟩ := square_point h hx hd
  obtain ⟨u,rfl⟩ := (isSquare_iff_exists_sq _).mp a
  have hu := square_reduction hx
  obtain ⟨l,hl,hml⟩ := half_term hu (by decide +kernel : red 2 A=1) hd b
  obtain ⟨m,hm,hmm⟩ := half_term hu (by decide +kernel : red 2 B=1) hd c
  let y := (u+l)*(u+m)
  have hy : red 2 y=(1+red 2 d*red 2 phi)^2 := by
    unfold y
    rw [map_mul,map_add,map_add,hu,hml,hmm,sq]
  refine ⟨y,?_,fun he => by rw [hy,he,zero_mul,add_zero,one_pow],
    fun he => by rw [hy,he]; decide +kernel⟩
  have he : y+A*d^2=(u+l)*(u+l+m) := by unfold y; linear_combination -hl
  have hf : y+B*d^2=(u+m)*(u+l+m) := by unfold y; linear_combination -hm
  refine ⟨(u+l)*(u+m)*(u+l+m),?_⟩
  rw [he,hf]
  unfold y
  ring

private theorem descent (d : ℤ) (hd : d≠0) (x : R) (hx : red 2 x=1) (h : P x (2*d)) : False := by
  have hd' : red 2 (d:R)=0 ∨ red 2 (d:R)=1 := by
    rw [map_intCast]
    exact (by decide +kernel : ∀ e : ZMod 2, (⟨e,0⟩:Rn 2)=0 ∨ (⟨e,0⟩:Rn 2)=1) d
  obtain ⟨y,hy,h0,h1⟩ := halve h hx hd'
  rcases hd' with he|ho
  · have he' : (2:ℤ) ∣ d :=
      (QuadraticAlgebra.algebraMap_dvd_iff.mp
        (show algebraMap ℤ R 2 ∣ (d:R) from (red2_zero _).mp he)).1
    obtain ⟨z,hz⟩ := he'
    have hz' : (d:R)=2*z := by exact_mod_cast hz
    exact descent z (by omega) y (h0 he) (by rw [←hz']; exact hy)
  · exact terminal hy (h1 ho) ho
termination_by d.natAbs
decreasing_by omega

theorem no_point {c d : ℤ} (ho : c % 2 = 1) (he : d % 2 = 0) (hd : d ≠ 0)
    (h : P ((c:R)^2) (d:R)) : False := by
  obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero he
  have hz' : (d:R)=2*z := by exact_mod_cast hz
  rw [hz'] at h
  apply descent z (by omega) _ _ h
  have hc : red 2 (c:R)=1 := by
    have hc' : c=2*(c/2)+1 := by omega
    rw [map_intCast, hc',Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
    rw [show (2:Rn 2)=0 by decide +kernel,zero_mul,zero_add]
  rw [map_pow,hc,one_pow]

end FctCube15.Golden
