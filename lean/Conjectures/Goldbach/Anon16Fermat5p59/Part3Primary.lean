import Conjectures.Goldbach.Anon16Fermat5p59.Part3Units0
import Conjectures.Goldbach.Anon16Fermat5p59.Part3Rows

/- The unit counting argument follows quietsmile's Anon16Fermat5p37 Part5Primary.
   The depth 22 is absent. A unit congruent to 1 modulo 59 supplies
   the last independent class via its image at a place above 709. -/
noncomputable section
namespace F559Real
local instance : Fact (Nat.Prime 709) := ⟨by decide +kernel⟩
namespace Digits

def Layer (k n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : J → Rˣ), Fintype.card J = 59^n ∧
    (∃ z, f z = 1) ∧ (∀ i, lam^k ∣ (f i:R)-1) ∧
      ∀ i j, lam^29 ∣ (f i:R)-(f j:R) → i=j

theorem layer0 : Layer 29 0 := by
  refine ⟨Unit,inferInstance,fun _ => 1,by simp,⟨(),rfl⟩,?_,?_⟩
  · simp
  · exact fun _ _ _ => Subsingleton.elim _ _

theorem layer_step {k n l : ℕ} (h : Layer l n)
    (unit : ∃ u : Rˣ, Digit k (u:R)) (hi : 0 < k) (hl : k+1 ≤ l) (hk : k+1 ≤ 29) :
    Layer k (n+1) := by
  obtain ⟨J,fj,f,hc,⟨z,hz⟩,hn,hj⟩ := h
  obtain ⟨u,hu⟩ := unit
  refine ⟨Fin 59 × J,inferInstance,fun i => u^i.1.val*f i.2,?_,⟨(0,z),?_⟩,?_,?_⟩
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

theorem layer27 : Layer 1 27 := by
  have h28 := layer_step layer0 unit28 (by decide) (by decide) (by decide)
  have h27 := layer_step h28 unit27 (by decide) (by decide) (by decide)
  have h26 := layer_step h27 unit26 (by decide) (by decide) (by decide)
  have h25 := layer_step h26 unit25 (by decide) (by decide) (by decide)
  have h24 := layer_step h25 unit24 (by decide) (by decide) (by decide)
  have h23 := layer_step h24 unit23 (by decide) (by decide) (by decide)
  have h21 := layer_step h23 unit21 (by decide) (by decide) (by decide)
  have h20 := layer_step h21 unit20 (by decide) (by decide) (by decide)
  have h19 := layer_step h20 unit19 (by decide) (by decide) (by decide)
  have h18 := layer_step h19 unit18 (by decide) (by decide) (by decide)
  have h17 := layer_step h18 unit17 (by decide) (by decide) (by decide)
  have h16 := layer_step h17 unit16 (by decide) (by decide) (by decide)
  have h15 := layer_step h16 unit15 (by decide) (by decide) (by decide)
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

theorem pow709unit (ρ : R →+* ZMod 709) (y : Rˣ) : (ρ y ^ 59)^12 = 1 := by
  rw [←pow_mul,show (59:ℕ)*12=709-1 by decide]
  exact ZMod.pow_card_sub_one_eq_one (y.isUnit.map ρ).ne_zero

theorem separate : ∀ a b : Fin 59, (664:ZMod 709)^a.val = 664^b.val → a=b := by
  decide +kernel

theorem primary_shape (P : Places) (e : R) (he : Primary e) :
    ∃ (u : Rˣ) (a : Fin 59) (y : Rˣ), FinalUnit P u ∧
      (u:R)^a.val = e*(y:R)^59 := by
  obtain ⟨J,fj,f,hc,⟨z,hz⟩,hn,hj⟩ := layer27
  obtain ⟨u,hu⟩ := unit29 P
  let I := J × Fin 59
  let g : I → Rˣ := fun i => f i.1 * u^i.2.val
  have hg (i : I) : lam^29 ∣ (g i:R)-(f i.1:R) := by
    have hd : lam^29 ∣ (u:R)^i.2.val-1 := by
      simpa using (hu.1.trans (sub_dvd_pow_sub_pow (u:R) 1 i.2.val))
    unfold g
    rw [Units.val_mul,Units.val_pow_eq_pow_val,← mul_sub_one]
    exact dvd_mul_of_dvd_right hd _
  have hg1 (i : I) : lam ∣ (g i:R)-1 := by
    rw [← sub_add_sub_cancel (g i:R) (f i.1:R) 1]
    exact dvd_add ((dvd_pow_self lam (by decide : 29 ≠ 0)).trans (hg i))
      (by simpa only [pow_one] using hn i.1)
  have inj (i j : I) (hd : lam^29 ∣ (g i:R)-(g j:R)) : i.1=j.1 := by
    apply hj
    simpa only [sub_sub_sub_cancel_left,sub_add_sub_cancel] using
      dvd_add (dvd_sub hd (hg i)) (hg j)
  have hi (i j : I) (v : Rˣ) (h : g i = g j * v^59) : i=j := by
    have heq := inj i j (rigid (hg1 i) (hg1 j)
      (by rw [h,Units.val_mul,Units.val_pow_eq_pow_val]) (rational_pow (v:R)))
    refine Prod.ext heq ?_
    unfold g at h
    rw [heq,mul_assoc] at h
    have hv := congrArg (fun a : Rˣ => (P.r (a:R))^12) (mul_left_cancel h)
    simp only [Units.val_pow_eq_pow_val,Units.val_mul,map_mul,map_pow,mul_pow,
      pow709unit,mul_one] at hv
    rw [pow_right_comm _ _ 12,pow_right_comm (P.r (u:R)) _ 12,hu.2.1] at hv
    exact separate _ _ hv
  have hcard : Fintype.card I = 59^28 := by
    rw [Fintype.card_prod,Fintype.card_fin,hc];decide
  obtain ⟨a,y,hy⟩ := cover hcard g hi he.1.unit
  have hval : (g a:R) = e*(y:R)^59 := by
    rw [hy,Units.val_mul,Units.val_pow_eq_pow_val,he.1.unit_spec]
  obtain ⟨n,hn'⟩ := he.2
  obtain ⟨m,hm⟩ := rational_pow (y:R)
  have ht : lam^29 ∣ (g a:R)-((n*m:ℤ):R) := by
    rw [hval,Int.cast_mul,show e*(y:R)^59-(n:R)*m=(e-n)*(y:R)^59+n*((y:R)^59-m) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (lam_ramified.dvd.trans hn') _) (dvd_mul_of_dvd_right hm _)
  have hz' : g (z,0) = 1 := by simp [g,hz]
  have ha : a.1=z := inj a (z,0) (rigid (hg1 a) (hg1 (z,0)) (t:=(g a:R))
    (by rw [hz',Units.val_one,one_mul]) ⟨n*m,ht⟩)
  refine ⟨u,a.2,y,hu,?_⟩
  simpa only [g,ha,hz,one_mul,Units.val_pow_eq_pow_val] using hval

end Digits

open Digits

/-- Detect the irregular direction with a pair of places over 709.
    The Galois multiplier is 2^44 modulo 59. -/
theorem primary_test (P : Places) (e : R) (he : Primary e) :
    (P.s e)^12 = (P.r e)^432 ∧ ((P.r e)^12 = 1 → ∃ t : R, e = t^59) := by
  obtain ⟨u,a,y,hu,h⟩ := primary_shape P e he
  have hm (ρ : R →+* ZMod 709) : ρ e ^ 12 = (ρ u ^ 12)^a.val := by
    rw [pow_right_comm,←map_pow ρ (u:R),h,map_mul,map_pow,mul_pow,pow709unit,mul_one]
  constructor
  · rw [hm,show (432:ℕ)=12*36 by decide,pow_mul (P.r e),hm,hu.2.1,hu.2.2,
      pow_right_comm (664:ZMod 709) a.val 36,show (664:ZMod 709)^36=584 by decide +kernel]
  · intro hr
    rw [hm,hu.2.1] at hr
    have ha := separate a 0 (by simpa using hr)
    rw [ha,Fin.val_zero,pow_zero] at h
    refine ⟨↑y⁻¹,?_⟩
    calc
      e = e*((y:R)*↑y⁻¹)^59 := by rw [y.mul_inv,one_pow,mul_one]
      _ = _ := by rw [mul_pow,←mul_assoc,←h,one_mul]

open Rows
variable {P : Places} {q b a : R}

theorem force_rows (h : Datum P q b a) (t : Factors P q b a)
    (ht : ∀ e : R, Primary e → (P.s e)^12 = (P.r e)^432) :
    P.r q = 0 ∧ P.s q = 0 := by
  obtain ⟨j,hj,er⟩ := residue_row h t P.r 1 432 (by decide) h.first t.row1
  obtain ⟨k,hk,es⟩ := residue_row h t P.s 2 12 dvd_rfl h.second t.row2
  by_cases hboth : j.val = 29 ∧ k.val = 29
  · exact ⟨hj hboth.1,hk hboth.2⟩
  exfalso
  obtain ⟨i,hi,l,hl,hil,m,hm,him,hlm⟩ := triples j k (not_and_or.mp hboth)
  have bad (x y : Fin 6) (hx : clearAt j k x) (hy : clearAt j k y)
      (hd : differ j k x y) : ix x = t.bad ∨ ix y = t.bad := by
    by_contra! hn
    have he := ht _ (t.primary (ix x) (ix y) hn.1 hn.2)
    apply hd
    rw [←er _ _ hn.1 hn.2 hx.1 hy.1,←es _ _ hn.1 hn.2 hx.2 hy.2,he,mul_right_comm]
  have distinct (x y : Fin 6) (hd : differ j k x y) : ix x ≠ ix y := by
    intro he
    apply hd
    rw [he,mul_comm]
  rcases bad i l hi hl hil with h₁|h₂
  · rcases bad l m hl hm hlm with h₂|h₃
    · exact distinct i l hil (h₁.trans h₂.symm)
    · exact distinct i m him (h₁.trans h₃.symm)
  · rcases bad i m hi hm him with h₁|h₃
    · exact distinct i l hil (h₁.trans h₂.symm)
    · exact distinct l m hlm (h₂.trans h₃.symm)

end F559Real
end
