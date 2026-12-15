import Conjectures.Goldbach.Anon16Fermat5p37.Part5Units0
import Conjectures.Goldbach.Anon16Fermat5p37.Part5Units1

noncomputable section
namespace F537Real
namespace Digits
open Extract
local instance : Fact (Nat.Prime 149) := ⟨by decide⟩

def Layer (k n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : J → Rˣ), Fintype.card J = 37^n ∧
    (∃ z, f z = 1) ∧ (∀ i, lam^k ∣ (f i:R)-1) ∧
      ∀ i j, lam^18 ∣ (f i:R)-(f j:R) → i=j

theorem layer0 : Layer 18 0 := by
  refine ⟨Unit,inferInstance,fun _ => 1,by simp,⟨(),rfl⟩,?_,?_⟩
  · simp
  · exact fun _ _ _ => Subsingleton.elim _ _

theorem layer_step {k n l : ℕ} (h : Layer l n)
    (unit : ∃ u : Rˣ, Digit k (u:R)) (hi : 0 < k) (hl : k+1 ≤ l) (hk : k+1 ≤ 18) :
    Layer k (n+1) := by
  obtain ⟨J,fj,f,hc,⟨z,hz⟩,hn,hj⟩ := h
  obtain ⟨u,hu⟩ := unit
  refine ⟨Fin 37 × J,inferInstance,fun i => u^i.1.val*f i.2,?_,⟨(0,z),?_⟩,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,hc,pow_succ,mul_comm]
  · simp [hz]
  · intro i
    rw [Units.val_mul,Units.val_pow_eq_pow_val]
    exact mul_near (near hi hu _) ((pow_dvd_pow lam (by omega : k ≤ l)).trans (hn _))
  · intro i j hd
    simp only [Units.val_mul,Units.val_pow_eq_pow_val] at hd
    obtain ⟨h₁,h₂⟩ := peel hi hk u.isUnit hu
      ((pow_dvd_pow lam hl).trans (hn _)) ((pow_dvd_pow lam hl).trans (hn _)) hd
    exact Prod.ext h₁ (hj _ _ h₂)

theorem layer16 : Layer 1 16 := by
  have h17 := layer_step layer0 unit17 (by decide) (by decide) (by decide)
  have h15 := layer_step h17 unit15 (by decide) (by decide) (by decide)
  have h14 := layer_step h15 unit14 (by decide) (by decide) (by decide)
  have h13 := layer_step h14 unit13 (by decide) (by decide) (by decide)
  have h12 := layer_step h13 unit12 (by decide) (by decide) (by decide)
  have h11 := layer_step h12 unit11 (by decide) (by decide) (by decide)
  have h10 := layer_step h11 unit10 (by decide) (by decide) (by decide)
  have h9 := layer_step h10 unit9 (by decide) (by decide) (by decide)
  have h8 := layer_step h9 unit8 (by decide) (by decide) (by decide)
  have h7 := layer_step h8 unit7 (by decide) (by decide) (by decide)
  have h6 := layer_step h7 unit6 (by decide) (by decide) (by decide)
  have h5 := layer_step h6 unit5 (by decide) (by decide) (by decide)
  have h4 := layer_step h5 unit4 (by decide) (by decide) (by decide)
  have h3 := layer_step h4 unit3 (by decide) (by decide) (by decide)
  have h2 := layer_step h3 unit2 (by decide) (by decide) (by decide)
  have h1 := layer_step h2 unit1 (by decide) (by decide) (by decide)
  exact h1

theorem pow149unit (ρ : R →+* ZMod 149) (y : Rˣ) : (ρ y ^ 37)^4 = 1 :=
  (show ∀ x : ZMod 149, x ≠ 0 → (x^37)^4 = 1 by decide +kernel)
    _ (y.isUnit.map ρ).ne_zero

theorem primary_shape (P : Places) (e : R) (he : Primary e) :
    ∃ (u : Rˣ) (a : Fin 37) (y : Rˣ), FinalUnit P u ∧
      (u:R)^a.val = e*(y:R)^37 := by
  obtain ⟨J,fj,f,hc,⟨z,hz⟩,hn,hj⟩ := layer16
  obtain ⟨u,hu⟩ := unit18 P
  let I := J × Fin 37
  let g : I → Rˣ := fun i => f i.1 * u^i.2.val
  have hg (i : I) : lam^18 ∣ (g i:R)-(f i.1:R) := by
    have hd : lam^18 ∣ (u:R)^i.2.val-1 := by
      simpa using (hu.1.trans (sub_dvd_pow_sub_pow (u:R) 1 i.2.val))
    unfold g
    rw [Units.val_mul,Units.val_pow_eq_pow_val,← mul_sub_one]
    exact dvd_mul_of_dvd_right hd _
  have hg1 (i : I) : lam ∣ (g i:R)-1 := by
    rw [← sub_add_sub_cancel (g i:R) (f i.1:R) 1]
    exact dvd_add ((dvd_pow_self lam (by decide : 18 ≠ 0)).trans (hg i))
      (by simpa only [pow_one] using hn i.1)
  have inj (i j : I) (hd : lam^18 ∣ (g i:R)-(g j:R)) : i.1=j.1 := by
    apply hj
    simpa only [sub_sub_sub_cancel_left,sub_add_sub_cancel] using
      dvd_add (dvd_sub hd (hg i)) (hg j)
  have hi (i j : I) (v : Rˣ) (h : g i = g j * v^37) : i=j := by
    have heq := inj i j (rigid (hg1 i) (hg1 j)
      (by rw [h,Units.val_mul,Units.val_pow_eq_pow_val]) (rational_pow (v:R)))
    refine Prod.ext heq ?_
    unfold g at h
    rw [heq,mul_assoc] at h
    have hv := congrArg (fun a : Rˣ => (P.r (a:R))^4) (mul_left_cancel h)
    simp only [Units.val_pow_eq_pow_val,Units.val_mul,map_mul,map_pow,mul_pow,
      pow149unit,mul_one,hu.2.1] at hv
    exact (show ∀ a b : Fin 37, ((120:ZMod 149)^a.val)^4 = (120^b.val)^4 → a=b by
      decide +kernel) _ _ hv
  have hcard : Fintype.card I = 37^17 := by
    rw [Fintype.card_prod,Fintype.card_fin,hc];decide
  obtain ⟨a,y,hy⟩ := cover hcard g hi he.1.unit
  have hval : (g a:R) = e*(y:R)^37 := by
    rw [hy,Units.val_mul,Units.val_pow_eq_pow_val,he.1.unit_spec]
  obtain ⟨n,hn'⟩ := he.2
  obtain ⟨m,hm⟩ := rational_pow (y:R)
  have ht : lam^18 ∣ (g a:R)-((n*m:ℤ):R) := by
    rw [hval,Int.cast_mul,show e*(y:R)^37-(n:R)*m=(e-n)*(y:R)^37+n*((y:R)^37-m) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (lam_ramified.dvd.trans hn') _) (dvd_mul_of_dvd_right hm _)
  have hz' : g (z,0) = 1 := by simp [g,hz]
  have ha : a.1=z := inj a (z,0) (rigid (hg1 a) (hg1 (z,0)) (t:=(g a:R))
    (by rw [hz',Units.val_one,one_mul]) ⟨n*m,ht⟩)
  refine ⟨u,a.2,y,hu,?_⟩
  simpa only [g,ha,hz,one_mul,Units.val_pow_eq_pow_val] using hval

end Digits

open Digits in
theorem primary_test (P : Places) (e : R) (he : Primary e) :
    (P.s e)^4 = (P.r e)^28 ∧ ((P.r e)^4 = 1 → ∃ t : R, e = t^37) := by
  obtain ⟨u,a,y,hu,h⟩ := primary_shape P e he
  have hm (ρ : R →+* ZMod 149) : ρ e ^ 4 = (ρ u ^ a.val)^4 := by
    rw [←map_pow ρ (u:R),h,map_mul,map_pow,mul_pow,pow149unit,mul_one]
  constructor
  · rw [hm,show (28:ℕ)=4*7 by decide,pow_mul (P.r e),hm,hu.2.1,hu.2.2]
    exact (show ∀ i : Fin 37, ((140:ZMod 149)^i.val)^4=((120^i.val)^4)^7 by decide +kernel) a
  · intro hr
    rw [hm,hu.2.1] at hr
    have ha := (show ∀ i : Fin 37, ((120:ZMod 149)^i.val)^4=1 → i.val=0 by decide +kernel) a hr
    rw [ha,pow_zero] at h
    refine ⟨↑y⁻¹,?_⟩
    calc
      e = e*((y:R)*↑y⁻¹)^37 := by rw [y.mul_inv,one_pow,mul_one]
      _ = _ := by rw [mul_pow,←mul_assoc,←h,one_mul]

end F537Real
