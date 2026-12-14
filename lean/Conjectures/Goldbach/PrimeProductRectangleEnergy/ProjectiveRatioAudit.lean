import Mathlib

open Finset
namespace ProjectiveEnergy

abbrev Triple (F : Type) := F × F × F
def triples {F : Type} (X : Finset F) : Finset (Triple F) := X ×ˢ (X ×ˢ X)

section Field
variable {F : Type} [Field F] [DecidableEq F]

def project (x : Triple F) : F×F := (x.1/x.2.2,x.2.1/x.2.2)
def bluePoint (x : Triple F) : F×F := (x.1/x.2.1,x.2.2/x.2.1)
def scale (t : F) (x : Triple F) : Triple F := (t*x.1,(t*x.2.1,t*x.2.2))
def matchScale (X : Finset F) (t : F) : Finset F := X.filter (fun x => t*x ∈ X)
def fiber (X : Finset F) (p : F×F) : Finset (Triple F) :=
  (triples X).filter (fun x => project x=p)

theorem graph_iff_dot (p q : Triple F) (hp : p.2.2≠0) (hq : q.2.1≠0) :
    (bluePoint q).2 = (project p).1*(bluePoint q).1+(project p).2 ↔
      p.1*q.1+p.2.1*q.2.1=p.2.2*q.2.2 := by
  change q.2.2/q.2.1=(p.1/p.2.2)*(q.1/q.2.1)+p.2.1/p.2.2 ↔ _
  constructor <;> intro h
  · field_simp [hp,hq] at h
    linear_combination -h
  · field_simp [hp,hq]
    linear_combination -h

theorem normal_eq_scale (x y : Triple F) (hx : x.2.2≠0) (hy : y.2.2≠0) :
    project x=project y ↔ y=scale (y.2.2/x.2.2) x := by
  constructor
  · intro h
    have h₁ : x.1/x.2.2=y.1/y.2.2 := congrArg Prod.fst h
    have h₂ : x.2.1/x.2.2=y.2.1/y.2.2 := congrArg Prod.snd h
    apply Prod.ext
    · change y.1=y.2.2/x.2.2*x.1
      field_simp [hx]
      exact ((div_eq_div_iff hx hy).mp h₁).symm.trans (mul_comm _ _)
    · apply Prod.ext
      · change y.2.1=y.2.2/x.2.2*x.2.1
        field_simp [hx]
        exact ((div_eq_div_iff hx hy).mp h₂).symm.trans (mul_comm _ _)
      · exact (div_mul_cancel₀ _ hx).symm
  · intro h
    have ht : y.2.2/x.2.2≠0 := div_ne_zero hy hx
    have key (u v : F) (hv : v≠0) :
        (y.2.2/x.2.2*u)/(y.2.2/x.2.2*v)=u/v := by field_simp [hv,ht]
    exact (congrArg project h).trans (Prod.ext (key _ _ hx) (key _ _ hx)) |>.symm

private theorem scale_mem_iff (X : Finset F) (t : F) (x : Triple F) :
    x∈triples (matchScale X t) ↔ x∈triples X ∧ scale t x∈triples X := by
  simp only [triples, matchScale, scale, Finset.mem_product, Finset.mem_filter]
  tauto

private theorem third_factor_ne (X : Finset F) (hnz : 0∉X) {x : Triple F} (hx : x∈triples X) :
    x.2.2≠0 := by
  have hm := (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2
  exact fun h => hnz (h ▸ hm)

def collisions (X : Finset F) : Finset (Triple F × Triple F) :=
  ((triples X) ×ˢ (triples X)).filter (fun z => project z.1=project z.2)

theorem collision_count_by_project (X : Finset F) :
    (collisions X).card = ∑ p∈(triples X).image project,(fiber X p).card^2 := by
  classical
  let C := collisions X
  let P := (triples X).image project
  have h := Finset.sum_fiberwise_of_maps_to (s:=C) (t:=P) (g:=fun z=>project z.1)
    (fun z hz => Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)
    (fun _ => (1:ℕ))
  have hc : (∑ p∈P,(C.filter (fun z=>project z.1=p)).card)=C.card := by
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using h
  rw [←hc]
  apply Finset.sum_congr rfl
  intro p _
  have he : C.filter (fun z=>project z.1=p) = fiber X p ×ˢ fiber X p := by
    ext z
    simp only [C,collisions,fiber,Finset.mem_filter,Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
      exact ⟨⟨h₁,h₄⟩,h₂,h₃.symm.trans h₄⟩
    · rintro ⟨⟨h₁,h₃⟩,h₂,h₄⟩
      exact ⟨⟨⟨h₁,h₂⟩,h₃.trans h₄.symm⟩,h₃⟩
  rw [he,Finset.card_product,pow_two]

theorem collision_count_by_scale [Fintype F] (X : Finset F) (hnz : 0∉X) :
    (collisions X).card = ∑ t : F, (matchScale X t).card^3 := by
  classical
  let S := (univ : Finset F).sigma (fun t => triples (matchScale X t))
  have hc : (collisions X).card = S.card := by
    let i (w : Triple F×Triple F) : Σ _ : F, Triple F := ⟨w.2.2.2/w.1.2.2,w.1⟩
    let j (z : Σ _ : F, Triple F) : Triple F×Triple F := (z.2,scale z.1 z.2)
    apply Finset.card_bij' (fun w _ => i w) (fun z _ => j z)
    · intro w hw
      obtain ⟨hmem,hEq⟩ := Finset.mem_filter.mp hw
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hmem
      have hs := (normal_eq_scale w.1 w.2 (third_factor_ne X hnz h1)
        (third_factor_ne X hnz h2)).mp hEq
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,(scale_mem_iff _ _ _).mpr ⟨h1,?_⟩⟩
      change scale (w.2.2.2/w.1.2.2) w.1 ∈ triples X
      rw [←hs]
      exact h2
    · intro z hz
      obtain ⟨h1,h2⟩ := (scale_mem_iff _ _ _).mp (Finset.mem_sigma.mp hz).2
      have hx := third_factor_ne X hnz h1
      have hy := third_factor_ne X hnz h2
      have hq : (scale z.1 z.2).2.2/z.2.2.2=z.1 := by
        change z.1*z.2.2.2/z.2.2.2=z.1
        exact mul_div_cancel_right₀ _ hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1,h2⟩,
        (normal_eq_scale _ _ hx hy).mpr (by rw [hq])⟩
    · intro w hw
      obtain ⟨hmem,hEq⟩ := Finset.mem_filter.mp hw
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hmem
      exact Prod.ext rfl ((normal_eq_scale w.1 w.2 (third_factor_ne X hnz h1)
        (third_factor_ne X hnz h2)).mp hEq).symm
    · intro z hz
      obtain ⟨h1,_⟩ := (scale_mem_iff _ _ _).mp (Finset.mem_sigma.mp hz).2
      refine Sigma.ext ?_ HEq.rfl
      change z.1*z.2.2.2/z.2.2.2=z.1
      exact mul_div_cancel_right₀ _ (third_factor_ne X hnz h1)
  rw [hc,Finset.card_sigma]
  simp only [triples,Finset.card_product]
  congr 1
  ext t
  ring

theorem ratio_third_moment [Fintype F] (X : Finset F) (hnz : 0∉X) :
    (∑ p∈(triples X).image project,(fiber X p).card^2) =
    ∑ t : F, (matchScale X t).card^3 :=
  (collision_count_by_project X).symm.trans (collision_count_by_scale X hnz)

end Field

theorem recover_pinned {s p p' : ℤ} {v : ℤ} (hs : s≠0)
    (h : v=p*s) (h' : v=p'*s) : p=p' :=
  (mul_right_cancel₀ hs) (h.symm.trans h')

section IntegerPin

private theorem cast_inj_box {s x y a b : ℕ} (hs : b-a<s)
    (hx : a≤x ∧ x≤b) (hy : a≤y ∧ y≤b)
    (hxy : (x:ZMod s)=(y:ZMod s)) : x=y := by
  have he := Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff x y s).mp hxy)
  have hlt : ((y:ℤ)-x).natAbs<s := by omega
  have hd : s∣((y:ℤ)-x).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr he
  have hz : ((y:ℤ)-x).natAbs=0 := by
    by_contra h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
  exact_mod_cast (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)).symm

abbrev PinWitness := (Triple ℕ × Triple ℕ) × ℕ
def integerPin (A B : Finset ℕ) (s : ℕ) : Finset PinWitness :=
  ((triples A ×ˢ triples (B.erase s)) ×ˢ A).filter (fun x =>
    x.1.1.1*x.1.2.1+x.1.1.2.1*x.1.2.2.1=x.1.1.2.2*x.1.2.2.2+x.2*s)
def modularDot {F : Type} [DecidableEq F] [Semiring F] (X Y : Finset F) :=
  (triples X ×ˢ triples Y).filter (fun x =>
    x.1.1*x.2.1+x.1.2.1*x.2.2.1=x.1.2.2*x.2.2.2)

private def redTrip (s : ℕ) (w : Triple ℕ) : Triple (ZMod s) :=
  ((w.1:ZMod s),(w.2.1:ZMod s),(w.2.2:ZMod s))

private theorem redTrip_mem (s : ℕ) {w : Triple ℕ} (X : Finset ℕ) (h : w∈triples X) :
    redTrip s w∈triples (X.image (fun i : ℕ => (i:ZMod s))) := by
  simp only [triples,Finset.mem_product,redTrip] at *
  exact ⟨Finset.mem_image_of_mem _ h.1,Finset.mem_image_of_mem _ h.2.1,
    Finset.mem_image_of_mem _ h.2.2⟩

private theorem redTrip_inj {s a b : ℕ} {w z : Triple ℕ} (X : Finset ℕ)
    (hle : b-a<s) (hX : ∀ i∈X, a ≤ i ∧ i ≤ b)
    (hw : w∈triples X) (hz : z∈triples X) (he : redTrip s w = redTrip s z) : w=z := by
  simp only [triples,Finset.mem_product] at hw hz
  exact Prod.ext
    (cast_inj_box hle (hX _ hw.1) (hX _ hz.1) (congrArg Prod.fst he))
    (Prod.ext
      (cast_inj_box hle (hX _ hw.2.1) (hX _ hz.2.1) (congrArg (fun t=>t.2.1) he))
      (cast_inj_box hle (hX _ hw.2.2) (hX _ hz.2.2) (congrArg (fun t=>t.2.2) he)))

theorem integer_pin_le_modular_dot {K s : ℕ} [Fact s.Prime] (A B : Finset ℕ)
    (hs : 3*K<s)
    (hA : ∀ p∈A, K ≤ p ∧ p ≤ 2*K) (hB : ∀ q∈B, 3*K ≤ q ∧ q ≤ 4*K) :
    (integerPin A B s).card ≤ (modularDot
      (A.image (fun p : ℕ => (p:ZMod s))) ((B.erase s).image (fun q : ℕ => (q:ZMod s)))).card := by
  classical
  let f (z : PinWitness) := (redTrip s z.1.1,redTrip s z.1.2)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hm,_⟩ := Finset.mem_product.mp hm
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨redTrip_mem s A h₁,redTrip_mem s (B.erase s) h₂⟩,?_⟩
    have hm := congrArg (fun t : ℕ => (t:ZMod s)) he
    simpa only [f,redTrip,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using hm
  · intro x hx y hy he
    obtain ⟨hxm,hxe⟩ := Finset.mem_filter.mp hx
    obtain ⟨hym,hye⟩ := Finset.mem_filter.mp hy
    obtain ⟨hx₀,_⟩ := Finset.mem_product.mp hxm
    obtain ⟨hy₀,_⟩ := Finset.mem_product.mp hym
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_product.mp hx₀
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_product.mp hy₀
    have hleft := redTrip_inj (s:=s) A (a:=K) (b:=2*K) (by omega) hA hx₁ hy₁ (congrArg Prod.fst he)
    have hright := redTrip_inj (s:=s) (B.erase s) (a:=3*K) (b:=4*K) (by omega)
      (fun _ hz => hB _ (Finset.mem_of_mem_erase hz)) hx₂ hy₂ (congrArg Prod.snd he)
    have he' : x.2*s=y.2*s := by
      change x.1.1.1*x.1.2.1+x.1.1.2.1*x.1.2.2.1=x.1.1.2.2*x.1.2.2.2+x.2*s at hxe
      change y.1.1.1*y.1.2.1+y.1.1.2.1*y.1.2.2.1=y.1.1.2.2*y.1.2.2.2+y.2*s at hye
      rw [←hleft,←hright] at hye
      omega
    have hprime : Nat.Prime s := Fact.out
    exact Prod.ext (Prod.ext hleft hright) (Nat.eq_of_mul_eq_mul_right hprime.pos he')

end IntegerPin

end ProjectiveEnergy
