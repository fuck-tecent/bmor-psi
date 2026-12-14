import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDavenportTerminalCount
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticSeparated

/- The double Cauchy recurrence for a tail support is the one used in
Vaughan, Proc. London Math. Soc. 52 (1986), Lemma 4. For fifth powers
the third difference is quadratic rather than linear, and is still
strictly increasing on the positive range. -/
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset
open KawadaWooley.QuarticDavenport (inc next collision_step endpoint_algebra)
open scoped Classical

def d₁ (h x : ℕ) := 5*h*x^4+10*h^2*x^3+10*h^3*x^2+5*h^4*x+h^5

def d₂ (p : ℕ × ℕ) (x : ℕ) :=
  20*p.1*p.2*x^3+30*p.1*p.2*(p.1+p.2)*x^2+
    10*p.1*p.2*(2*p.1^2+3*p.1*p.2+2*p.2^2)*x+
    5*p.1*p.2*(p.1^3+2*p.1^2*p.2+2*p.1*p.2^2+p.2^3)

def thirdFactor (h k l x : ℕ) :=
  6*x^2+6*(h+k+l)*x+2*(h^2+k^2+l^2)+3*(h*k+h*l+k*l)

def d₃ (p : (ℕ × ℕ) × ℕ) (x : ℕ) :=
  10*p.1.1*p.1.2*p.2*thirdFactor p.1.1 p.1.2 p.2 x

theorem d₁_eq (h x : ℕ) : (x+h)^5=x^5+d₁ h x := by unfold d₁;ring
theorem next_d₁ : next d₁=d₂ := by
  funext p x
  apply Nat.sub_eq_of_eq_add
  unfold d₁ d₂
  ring

theorem next_d₂ : next d₂=d₃ := by
  funext p x
  apply Nat.sub_eq_of_eq_add
  unfold d₂ d₃ thirdFactor
  ring

theorem monotone_d₁ (h : ℕ) : Monotone (d₁ h) := by
  intro x y hxy;unfold d₁;gcongr
theorem monotone_d₂ (h : ℕ × ℕ) : Monotone (d₂ h) := by
  intro x y hxy;unfold d₂;gcongr

private def divTriples (ab : ℕ × ℕ) :=
  let D := (ab.2-ab.1).divisors
  (D ×ˢ D) ×ˢ D

/-- The third fifth-power difference has at most τ(d)^3 representations at
every positive d. The three shifts divide d, and they determine the base. -/
theorem third_count (H N : ℕ) (X A : Finset ℕ) :
    inc ((Icc 1 H ×ˢ Icc 1 N) ×ˢ Icc 1 N) X A d₃ ≤
      ∑ ab ∈ A ×ˢ A, (ab.2-ab.1).divisors.card ^ 3 := by
  classical
  let S := (A ×ˢ A).sigma divTriples
  let F (z : (s : ((ℕ × ℕ) × ℕ) × ℕ) × ℕ) : (v : ℕ × ℕ) × ((ℕ × ℕ) × ℕ) :=
    ⟨(z.1.2,z.1.2+d₃ z.1.1 z.2),z.1.1⟩
  have hc : inc ((Icc 1 H ×ˢ Icc 1 N) ×ˢ Icc 1 N) X A d₃ ≤ S.card := by
    apply card_le_card_of_injOn F
    · rintro ⟨⟨⟨⟨h,k⟩,l⟩,a⟩,x⟩ hz
      obtain ⟨hha,hx⟩ := mem_sigma.mp hz
      obtain ⟨hh,ha⟩ := mem_product.mp hha
      obtain ⟨hh,hl⟩ := mem_product.mp hh
      obtain ⟨hh,hk⟩ := mem_product.mp hh
      have hp := (mem_Icc.mp hh).1
      have kp := (mem_Icc.mp hk).1
      have lp := (mem_Icc.mp hl).1
      have hz' : d₃ ((h,k),l) x ≠ 0 := by unfold d₃ thirdFactor;dsimp;positivity
      apply mem_sigma.mpr
      refine ⟨mem_product.mpr ⟨ha,(mem_filter.mp hx).2⟩,?_⟩
      change ((h,k),l) ∈ divTriples (a,a+d₃ ((h,k),l) x)
      simp only [divTriples,Nat.add_sub_cancel_left,mem_product,Nat.mem_divisors,hz',ne_eq,
        not_false_eq_true,and_true]
      dsimp [d₃]
      constructor
      · constructor
        · exact ⟨10*k*l*thirdFactor h k l x,by ring⟩
        · exact ⟨10*h*l*thirdFactor h k l x,by ring⟩
      · exact ⟨10*h*k*thirdFactor h k l x,by ring⟩
    · rintro ⟨⟨u,a⟩,x⟩ hz ⟨⟨v,b⟩,y⟩ hv he
      have huv : u=v := congrArg (fun z => z.2) he
      have hab : a=b := congrArg (fun z => z.1.1) he
      subst v b
      have he' : a+d₃ u x=a+d₃ u y := congrArg (fun z => z.1.2) he
      obtain ⟨hh,hl⟩ := mem_product.mp (mem_product.mp (mem_sigma.mp hz).1).1
      obtain ⟨hh,hk⟩ := mem_product.mp hh
      have hp := (mem_Icc.mp hh).1
      have kp := (mem_Icc.mp hk).1
      have lp := (mem_Icc.mp hl).1
      have hp' : 0 < 10*u.1.1*u.1.2*u.2 := by positivity
      have hl' := Nat.eq_of_mul_eq_mul_left hp' (show d₃ u x=d₃ u y by omega)
      have hmono : StrictMono (thirdFactor u.1.1 u.1.2 u.2) := by
        intro i j hij
        dsimp [thirdFactor]
        gcongr
      have hxy : x=y := hmono.injective hl'
      subst y;rfl
  apply hc.trans_eq
  simp only [S,card_sigma,divTriples,card_product,pow_succ,pow_zero,one_mul]

end KawadaWooley.QuinticDavenport

noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset
open KawadaWooley.QuarticDavenport (inc next collision_step endpoint_algebra)
open scoped Classical

def energyPairs (X A : Finset ℕ) :=
  ((X ×ˢ A) ×ˢ (X ×ˢ A)).filter (fun z =>
    z.1.1^5+z.1.2=z.2.1^5+z.2.2)

theorem energy_count_mask (X A : Finset ℕ) (H : ℕ)
    (R : ℕ → ℕ → Prop) [DecidableRel R] (hs : ∀ {x y}, R x y → R y x)
    (hH : ∀ x ∈ X, ∀ y ∈ X, ∀ a ∈ A, ∀ b ∈ A,
      R x y → x < y → x^5+a=y^5+b → y-x ≤ H) :
    ((energyPairs X A).filter (fun p => R p.1.1 p.2.1)).card ≤ X.card*A.card+2*inc (Icc 1 H) X A d₁ := by
  let E := (energyPairs X A).filter (fun p => R p.1.1 p.2.1)
  let U := E.filter (fun z => z.1.1 < z.2.1)
  let D := (X ×ˢ A).image (fun p => (p,p))
  have hsub : E ⊆ D ∪ U ∪ U.image Prod.swap := by
    rintro ⟨⟨x,a⟩,y,b⟩ hz
    obtain ⟨hz,hR⟩ := mem_filter.mp hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hxa,hyb⟩ := mem_product.mp hz
    rcases lt_trichotomy x y with h|h|h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hxa,hyb⟩,he⟩,hR⟩,h⟩))
    · subst y
      have hab : a=b := by dsimp at he;omega
      subst b
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,hxa,rfl⟩))
    · apply mem_union_right _
      exact mem_image.mpr ⟨((y,b),(x,a)),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hyb,hxa⟩,he.symm⟩,hs hR⟩,h⟩,rfl⟩
  have hU : U.card ≤ inc (Icc 1 H) X A d₁ := by
    let F (z : (ℕ × ℕ) × (ℕ × ℕ)) : (s : ℕ × ℕ) × ℕ := ⟨(z.2.1-z.1.1,z.2.2),z.1.1⟩
    apply card_le_card_of_injOn F
    · rintro ⟨⟨x,a⟩,y,b⟩ hz
      obtain ⟨hz,hxy⟩ := mem_filter.mp hz
      obtain ⟨hz,hR⟩ := mem_filter.mp hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hxa,hyb⟩ := mem_product.mp hz
      obtain ⟨hx,ha⟩ := mem_product.mp hxa
      obtain ⟨hy,hb⟩ := mem_product.mp hyb
      have hh := hH _ hx _ hy _ ha _ hb hR hxy he
      dsimp at he hxy
      have hd := d₁_eq (y-x) x
      rw [show x+(y-x)=y by omega] at hd
      have he' : b+d₁ (y-x) x=a := by omega
      apply mem_sigma.mpr
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [F];omega,hh⟩,hb⟩,?_⟩
      exact mem_filter.mpr ⟨hx,he' ▸ ha⟩
    · rintro ⟨⟨x,a⟩,y,b⟩ hz ⟨⟨u,c⟩,v,d⟩ hw he
      have hl := (mem_filter.mp hz).2
      have hl' := (mem_filter.mp hw).2
      have heq := (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
      have heq' := (mem_filter.mp (mem_filter.mp (mem_filter.mp hw).1).1).2
      have hx : x=u := congrArg (fun z => z.2) he
      have hb : b=d := congrArg (fun z => z.1.2) he
      have hh : y-x=v-u := congrArg (fun z => z.1.1) he
      subst u d
      dsimp at hl hl' heq heq'
      have hy : y=v := by omega
      subst v
      have ha : a=c := by omega
      subst c;rfl
  have hd : D.card ≤ X.card*A.card := by
    simpa only [card_product] using (card_image_le (s := X ×ˢ A) (f := fun p => (p,p)))
  have hs := card_image_le (s := U) (f := Prod.swap)
  have hc := (card_le_card hsub).trans (card_union_le ..)
  have hu := card_union_le D U
  dsimp only [E] at hc
  omega

theorem energy_count (X A : Finset ℕ) (H : ℕ)
    (hH : ∀ x ∈ X, ∀ y ∈ X, ∀ a ∈ A, ∀ b ∈ A,
      x < y → x^5+a=y^5+b → y-x ≤ H) :
    (energyPairs X A).card ≤ X.card*A.card+2*inc (Icc 1 H) X A d₁ := by
  simpa only [filter_true_of_mem (fun _ _ => True.intro)] using
    energy_count_mask X A H (fun _ _ => True) (fun _ => True.intro)
      (fun x hx y hy a ha b hb _ => hH x hx y hy a ha b hb)

end KawadaWooley.QuinticDavenport

noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset
open KawadaWooley.QuarticDavenport (inc next collision_step endpoint_algebra)
open scoped Classical

/-- An unweighted support form of Vaughan's terminal mean. D bounds τ(d)
on positive differences of two elements of the tail support. -/
theorem support_energy (S A : Finset ℕ) (H N : ℕ) (D X : ℝ)
    (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ A, ∀ b ∈ A,
      x < y → x^5+a=y^5+b → y-x ≤ H)
    (hN : ∀ x ∈ S, x ≤ N)
    (hS : (S.card:ℝ) ≤ X)
    (hH₁ : (H:ℝ) ≤ X)
    (hH₂ : (H:ℝ)^2*N ≤ X^2)
    (hH₃ : (H:ℝ)^3*N*A.card ≤ X^4)
    (hτ : ∀ a ∈ A, ∀ b ∈ A, ((b-a).divisors.card:ℝ) ≤ D) :
    ((energyPairs S A).card:ℝ) ≤ 9*X*A.card*D := by
  let m₁ := inc (Icc 1 H) S A d₁
  let m₂ := inc (Icc 1 H ×ˢ Icc 1 N) S A d₂
  let m₃ := inc ((Icc 1 H ×ˢ Icc 1 N) ×ˢ Icc 1 N) S A d₃
  have hc₁ : m₁^2 ≤ H*A.card*(m₁+2*m₂) := by
    simpa only [m₁,m₂,Nat.card_Icc,Nat.add_sub_cancel,next_d₁] using
      collision_step (Icc 1 H) S A d₁ N hN (fun i _ => monotone_d₁ i)
  have hc₂ : m₂^2 ≤ H*N*A.card*(m₂+2*m₃) := by
    simpa only [m₂,m₃,card_product,Nat.card_Icc,Nat.add_sub_cancel,next_d₂] using
      collision_step (Icc 1 H ×ˢ Icc 1 N) S A d₂ N hN (fun i _ => monotone_d₂ i)
  have hc₃ : (m₃:ℝ) ≤ (A.card:ℝ)^2*D^3 := by
    have ht := third_count H N S A
    calc
      _ ≤ ((∑ ab ∈ A ×ˢ A,(ab.2-ab.1).divisors.card^3 : ℕ):ℝ) := by exact_mod_cast ht
      _ = ∑ ab ∈ A ×ˢ A, ((ab.2-ab.1).divisors.card:ℝ)^3 := by simp only [Nat.cast_sum,Nat.cast_pow]
      _ ≤ ∑ _ ∈ A ×ˢ A,D^3 := by
        apply sum_le_sum;intro ab hab
        exact pow_le_pow_left₀ (by positivity) (hτ _ (mem_product.mp hab).1 _ (mem_product.mp hab).2) _
      _ = _ := by simp [sq]
  have hM := endpoint_algebra (m₁ := (m₁:ℝ)) (m₂ := (m₂:ℝ)) (m₃ := (m₃:ℝ))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hD hX hH₁ hH₂ hH₃ (by exact_mod_cast hc₁) (by exact_mod_cast hc₂) hc₃
  have he := energy_count S A H hgap
  calc
    ((energyPairs S A).card:ℝ) ≤ (S.card:ℝ)*A.card+2*m₁ := by exact_mod_cast he
    _ ≤ X*A.card+2*(4*X*A.card*D) := by gcongr
    _ ≤ 9*X*A.card*D := by nlinarith [mul_nonneg (show 0 ≤ X*A.card by positivity) (sub_nonneg.mpr hD)]

end KawadaWooley.QuinticDavenport
