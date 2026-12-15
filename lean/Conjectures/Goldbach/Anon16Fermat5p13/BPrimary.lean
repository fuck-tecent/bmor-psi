import Conjectures.Goldbach.Anon16Fermat5p13.BUnits
import Conjectures.Goldbach.Anon16Fermat5p13.BBucket

noncomputable section
namespace F513Real
open Digits

/-- Kummer's primary unit criterion for the real subfield of conductor 13.
The five units below have respective depths one through five at λ.
Comparison of the first differing coefficient distinguishes all 13^5 products. -/
theorem primary {x : R} (hx : IsUnit x) (h : ∃ n : ℤ, (13:R) ∣ x - n) : ∃ y : R, x = y^13 := by
  let I := Fin 13 × Fin 13 × Fin 13 × Fin 13 × Fin 13
  have hc : Fintype.card I = 13^5 := by
    simp only [I,Fintype.card_prod,Fintype.card_fin]
    decide
  obtain ⟨u1,hu1⟩ := unit1
  obtain ⟨u2,hu2⟩ := unit2
  obtain ⟨u3,hu3⟩ := unit3
  obtain ⟨u4,hu4⟩ := unit4
  obtain ⟨u5,hu5⟩ := unit5
  let f : I → Rˣ := fun a => u1 ^ a.1.val * (u2 ^ a.2.1.val * (u3 ^ a.2.2.1.val * (u4 ^ a.2.2.2.1.val * (u5 ^ a.2.2.2.2.val * (1)))))

  have h6 (_ : I) : lam^6 ∣ (1:R)-1 := by simp
  have h5 (a : I) : lam^5 ∣ (u5:R) ^ a.2.2.2.2.val * (1)-1 :=
    mul_near (near (by decide) hu5 _) ((pow_dvd_pow lam (by decide : 5 ≤ 6)).trans (h6 a))
  have h4 (a : I) : lam^4 ∣ (u4:R) ^ a.2.2.2.1.val * ((u5:R) ^ a.2.2.2.2.val * (1))-1 :=
    mul_near (near (by decide) hu4 _) ((pow_dvd_pow lam (by decide : 4 ≤ 5)).trans (h5 a))
  have h3 (a : I) : lam^3 ∣ (u3:R) ^ a.2.2.1.val * ((u4:R) ^ a.2.2.2.1.val * ((u5:R) ^ a.2.2.2.2.val * (1)))-1 :=
    mul_near (near (by decide) hu3 _) ((pow_dvd_pow lam (by decide : 3 ≤ 4)).trans (h4 a))
  have h2 (a : I) : lam^2 ∣ (u2:R) ^ a.2.1.val * ((u3:R) ^ a.2.2.1.val * ((u4:R) ^ a.2.2.2.1.val * ((u5:R) ^ a.2.2.2.2.val * (1))))-1 :=
    mul_near (near (by decide) hu2 _) ((pow_dvd_pow lam (by decide : 2 ≤ 3)).trans (h3 a))
  have h1 (a : I) : lam^1 ∣ (u1:R) ^ a.1.val * ((u2:R) ^ a.2.1.val * ((u3:R) ^ a.2.2.1.val * ((u4:R) ^ a.2.2.2.1.val * ((u5:R) ^ a.2.2.2.2.val * (1)))))-1 :=
    mul_near (near (by decide) hu1 _) ((pow_dvd_pow lam (by decide : 1 ≤ 2)).trans (h2 a))

  have hf (a : I) : lam ∣ (f a : R)-1 := by
    simpa only [f,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_one,pow_one] using h1 a
  have inj (a b : I) (hd : lam^6 ∣ (f a : R)-(f b : R)) : a=b := by
    simp only [f,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_one] at hd
    obtain ⟨he1,hd⟩ := peel (by decide) (by decide) u1.isUnit hu1 (h2 a) (h2 b) hd
    obtain ⟨he2,hd⟩ := peel (by decide) (by decide) u2.isUnit hu2 (h3 a) (h3 b) hd
    obtain ⟨he3,hd⟩ := peel (by decide) (by decide) u3.isUnit hu3 (h4 a) (h4 b) hd
    obtain ⟨he4,hd⟩ := peel (by decide) (by decide) u4.isUnit hu4 (h5 a) (h5 b) hd
    obtain ⟨he5,_⟩ := peel (by decide) (by decide) u5.isUnit hu5 (h6 a) (h6 b) hd

    exact Prod.ext he1 (Prod.ext he2 (Prod.ext he3 (Prod.ext he4 he5)))
  have hi (a b : I) (v : Rˣ) (e : f a = f b * v^13) : a=b := by
    apply inj
    exact rigid (hf a) (hf b) (by rw [e,Units.val_mul,Units.val_pow_eq_pow_val]) (rational_pow (v:R))
  obtain ⟨a,v,he⟩ := cover hc f hi hx.unit
  have hval : (f a:R) = x*(v:R)^13 := by
    rw [he,Units.val_mul,Units.val_pow_eq_pow_val,hx.unit_spec]
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := rational_pow (v:R)
  have ht : lam^6 ∣ (f a:R)-((n*m:ℤ):R) := by
    rw [hval,Int.cast_mul,show x*(v:R)^13-(n:R)*m=(x-n)*(v:R)^13+n*((v:R)^13-m) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (lam_ramified.dvd.trans hn) _) (dvd_mul_of_dvd_right hm _)
  let z : I := (0,0,0,0,0)
  have hz : f z = 1 := by simp [f,z]
  have ha : a=z := inj _ _ (rigid (hf a) (hf z) (t:=(f a:R))
    (by rw [hz,Units.val_one,one_mul]) ⟨n*m,ht⟩)
  have hunit : hx.unit = (v⁻¹)^13 := by
    rw [ha,hz] at he
    rw [inv_pow,eq_inv_iff_mul_eq_one]
    exact he.symm
  exact ⟨↑v⁻¹,by rw [←hx.unit_spec,hunit,Units.val_pow_eq_pow_val]⟩

end F513Real
