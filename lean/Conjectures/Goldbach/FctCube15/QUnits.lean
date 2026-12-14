import Conjectures.Goldbach.FctCube15.QPID

open NumberField NumberField.InfinitePlace Module

namespace FctCube15.Quintic

noncomputable def e : 𝓞 K := A-1
noncomputable def f : 𝓞 K := A^2+A^3-1

noncomputable def E : (𝓞 K)ˣ := Units.mkOfMulEqOne e (A^4+A^3+A^2+A+1) (by
  unfold e
  linear_combination A_relation)
noncomputable def U : (𝓞 K)ˣ := Units.mkOfMulEqOne f (A^4-A^3+A^2-1) (by
  unfold f
  linear_combination A^2*A_relation)

theorem e_unit : IsUnit e := ⟨E,rfl⟩
theorem f_unit : IsUnit f := ⟨U,rfl⟩

theorem sq_parity {p q r s t : ℤ} (x : 𝓞 K)
    (h : (p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4=x^2) : 2∣q ∧ 2∣s := by
  obtain ⟨i,j,k,l,m,rfl⟩ := integralCoordinates x
  have h' := coordinates_unique A_relation
    (p:=p-(i^2+4*j*m+4*k*l)) (q:=q-2*(i*j+2*k*m+l^2))
    (r:=r-(2*i*k+j^2+4*l*m)) (s:=s-2*(i*l+j*k+m^2)) (t:=t-(2*i*m+2*j*l+k^2))
    (by
      push_cast
      linear_combination h + ((m:𝓞 K)^2*A^3+(2*k*m+l^2:𝓞 K)*A+
        (2*j*m+2*k*l:𝓞 K)+2*l*m*A^2)*A_relation)
  omega

private def SignedSq (z : 𝓞 K) := ∃ x : 𝓞 K, z=x^2 ∨ z= -(x^2)

private theorem non_square {p q r s t : ℤ} {z : 𝓞 K}
    (hz : z=(p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4) (ho : ¬2∣q ∨ ¬2∣s) : ¬SignedSq z := by
  rintro ⟨x,h|h⟩
  · have hs := sq_parity x (hz.symm.trans h)
    omega
  · have hs := sq_parity (p:= -p) (q:= -q) (r:= -r) (s:= -s) (t:= -t) x (by
      push_cast
      linear_combination hz-h)
    omega

private theorem independent :
    ¬SignedSq e ∧ ¬SignedSq f ∧ ¬SignedSq (e*f) := by
  refine ⟨non_square (p:= -1) (q:=1) (r:=0) (s:=0) (t:=0) ?_ (by decide),
    non_square (p:= -1) (q:=0) (r:=1) (s:=1) (t:=0) ?_ (by decide),
    non_square (p:=1) (q:= -1) (r:= -1) (s:=0) (t:=1) ?_ (by decide)⟩ <;>
    simp only [e,f,Int.cast_neg,Int.cast_one,Int.cast_zero] <;> ring

theorem unit_rank : NumberField.Units.rank K = 2 := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,complex_places]

private noncomputable def i₀ : Fin (NumberField.Units.rank K) := ⟨0,by rw [unit_rank]; decide⟩
private noncomputable def i₁ : Fin (NumberField.Units.rank K) := ⟨1,by rw [unit_rank]; decide⟩
private noncomputable def g := NumberField.Units.fundSystem K i₀
private noncomputable def h := NumberField.Units.fundSystem K i₁

private theorem unit_powers (x : (𝓞 K)ˣ) :
    ∃ a : ℤ × ℤ, x = g^a.1*h^a.2 ∨ x = -(g^a.1*h^a.2) := by
  obtain ⟨⟨z,c⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  have hset : (Finset.univ : Finset (Fin (NumberField.Units.rank K))) = {i₀,i₁} := by
    ext i
    have hi : i.val < 2 := i.isLt.trans_eq unit_rank
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,true_iff]
    change i.val=0 ∨ i.val=1
    omega
  change x = (z : (𝓞 K)ˣ) * ∏ i, NumberField.Units.fundSystem K i ^ c i at he
  rw [hset,Finset.prod_insert (by simp [i₀,i₁]),Finset.prod_singleton] at he
  refine ⟨(c i₀,c i₁),?_⟩
  have ho : Odd (finrank ℚ K) := by rw [degree]; decide
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank ho z with hz|hz
  · left; simpa only [g,h,hz,one_mul] using he
  · right; simpa only [g,h,hz,neg_one_mul] using he

private noncomputable def expPair (x : (𝓞 K)ˣ) := (unit_powers x).choose
private noncomputable def tag (x : (𝓞 K)ˣ) : Fin 4 :=
  let a := expPair x
  ⟨(2*(a.1 % 2)+a.2 % 2).toNat, by omega⟩

private theorem same_tag {x y : (𝓞 K)ˣ} (he : tag x = tag y) :
    ∃ z : 𝓞 K, (x:𝓞 K) = y*z^2 ∨ (x:𝓞 K) = -(y*z^2) := by
  let a := expPair x
  let b := expPair y
  let i := (a.1-b.1)/2
  let j := (a.2-b.2)/2
  have hp : (2*(a.1 % 2)+a.2 % 2).toNat = (2*(b.1 % 2)+b.2 % 2).toNat := congrArg Fin.val he
  have hz : g^a.1*h^a.2 = g^b.1*h^b.2*(g^i*h^j)^2 := by
    rw [mul_pow, mul_mul_mul_comm, sq, sq, ← zpow_add, ← zpow_add, ← zpow_add, ← zpow_add,
      show b.1+(i+i)=a.1 by unfold i; omega, show b.2+(j+j)=a.2 by unfold j; omega]
  have hx : x=g^a.1*h^a.2 ∨ x= -(g^a.1*h^a.2) := (unit_powers x).choose_spec
  have hy : y=g^b.1*h^b.2 ∨ y= -(g^b.1*h^b.2) := (unit_powers y).choose_spec
  rw [hz] at hx
  refine ⟨↑(g^i*h^j),?_⟩
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy]

private theorem key_one {x : (𝓞 K)ˣ} (he : tag x = tag 1) : SignedSq (x:𝓞 K) := by
  obtain ⟨z,hz⟩ := same_tag he
  exact ⟨z, by simpa using hz⟩

private theorem key_prod {x y : (𝓞 K)ˣ} (he : tag x = tag y) :
    SignedSq ((x:𝓞 K)*(y:𝓞 K)) := by
  obtain ⟨z,hz⟩ := same_tag he
  refine ⟨(y:𝓞 K)*z,?_⟩
  rcases hz with hz|hz
  · left; rw [hz]; ring
  · right; rw [hz]; ring

private theorem key_cancel {x y : (𝓞 K)ˣ} (he : tag (x*y) = tag y) : SignedSq (x:𝓞 K) := by
  obtain ⟨z,hz⟩ := same_tag he
  rw [Units.val_mul,mul_comm] at hz
  have hy : (y:𝓞 K) ≠ 0 := y.ne_zero
  refine ⟨z,?_⟩
  rcases hz with hz|hz
  · exact .inl (mul_left_cancel₀ hy hz)
  · rw [← mul_neg] at hz
    exact .inr (mul_left_cancel₀ hy hz)

private theorem tag_cases (x : (𝓞 K)ˣ) :
    tag x=tag 1 ∨ tag x=tag E ∨ tag x=tag U ∨ tag x=tag (E*U) := by
  obtain ⟨he,hf,hef⟩ := independent
  have he1 : tag E ≠ tag 1 := fun h => he (key_one h)
  have hf1 : tag U ≠ tag 1 := fun h => hf (key_one h)
  have hef1 : tag (E*U) ≠ tag 1 := fun h => hef (key_one h)
  have hef2 : tag E ≠ tag U := fun h => hef (key_prod h)
  have hef3 : tag (E*U) ≠ tag U := fun h => he (key_cancel h)
  have hef4 : tag (E*U) ≠ tag E := fun h => hf (key_cancel (by rw [mul_comm]; exact h))
  have hcard : ({tag 1,tag E,tag U,tag (E*U)} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem,Ne.symm he1,Ne.symm hf1,Ne.symm hef1,hef2,
      Ne.symm hef3,Ne.symm hef4]
  simpa only [Finset.mem_insert,Finset.mem_singleton] using
    (show tag x ∈ ({tag 1,tag E,tag U,tag (E*U)} : Finset (Fin 4)) by rw [hcard]; simp)

theorem unit_cases (x : 𝓞 K) (hu : IsUnit x) :
    ∃ z : 𝓞 K, x=z^2 ∨ x= -(z^2) ∨ x=e*z^2 ∨ x= -(e*z^2) ∨ x=f*z^2 ∨
      x= -(f*z^2) ∨ x=(e*f)*z^2 ∨ x= -((e*f)*z^2) := by
  obtain ⟨u,rfl⟩ := hu
  rcases tag_cases u with h|h|h|h
  · obtain ⟨z,hz⟩ := key_one h
    exact ⟨z, by tauto⟩
  · obtain ⟨z,hz⟩ := same_tag h
    change (u:𝓞 K) = e*z^2 ∨ (u:𝓞 K) = -(e*z^2) at hz
    exact ⟨z, by tauto⟩
  · obtain ⟨z,hz⟩ := same_tag h
    change (u:𝓞 K) = f*z^2 ∨ (u:𝓞 K) = -(f*z^2) at hz
    exact ⟨z, by tauto⟩
  · obtain ⟨z,hz⟩ := same_tag h
    change (u:𝓞 K) = (e*f)*z^2 ∨ (u:𝓞 K) = -((e*f)*z^2) at hz
    exact ⟨z, by tauto⟩

end FctCube15.Quintic
