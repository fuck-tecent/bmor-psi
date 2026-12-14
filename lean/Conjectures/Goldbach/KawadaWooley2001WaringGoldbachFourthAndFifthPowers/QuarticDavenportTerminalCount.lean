import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDifference
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticShiftEnergy

/- The collision recurrence follows R. C. Vaughan, “On Waring's problem for smaller
exponents”, Proc. London Math. Soc. (3) 52 (1986), 445–463, Lemma 4,
equations (3.5)–(3.7), doi:10.1112/plms/s3-52.3.445.
We use the unweighted case and orient each shift positively. -/
noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset
open scoped Classical

def starts {ι : Type*} (X A : Finset ℕ) (f : ι → ℕ → ℕ) (s : ι × ℕ) :=
  X.filter (fun x => s.2+f s.1 x ∈ A)

def triples {ι : Type*} (H : Finset ι) (X A : Finset ℕ) (f : ι → ℕ → ℕ) :=
  (H ×ˢ A).sigma (fun s => starts X A f s)

def inc {ι : Type*} (H : Finset ι) (X A : Finset ℕ) (f : ι → ℕ → ℕ) : ℕ :=
  (triples H X A f).card

def next {ι : Type*} (f : ι → ℕ → ℕ) (u : ι × ℕ) (x : ℕ) := f u.1 (x+u.2)-f u.1 x

private theorem sq_count (S : Finset ℕ) :
    S.card^2 = S.card+2*((S ×ˢ S).filter (fun p => p.1<p.2)).card := by
  rw [card_product_filter_lt]
  have hc (n : ℕ) : n^2=n+2*n.choose 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      norm_num only [Nat.reduceAdd] at *
      rw [add_sq]
      omega
  exact hc _

/-- One Cauchy step on the support of the tail. Every pair of different
starting points gives a positive new shift. -/
theorem collision_step {ι : Type*} (H : Finset ι) (X A : Finset ℕ) (f : ι → ℕ → ℕ)
    (N : ℕ) (hX : ∀ x ∈ X, x ≤ N) (hf : ∀ i ∈ H, Monotone (f i)) :
    (inc H X A f)^2 ≤ H.card*A.card*(inc H X A f +
      2*inc (H ×ˢ Icc 1 N) X A (next f)) := by
  classical
  let S := H ×ˢ A
  let B (s : ι × ℕ) := starts X A f s
  let T (s : ι × ℕ) := ((B s) ×ˢ (B s)).filter (fun p => p.1<p.2)
  have hc : (inc H X A f)^2 ≤ S.card*∑ s ∈ S,(B s).card^2 := by
    simpa only [inc,triples,card_sigma,S,B,Nat.cast_id] using sq_sum_le_card_mul_sum_sq (s := S) (f := fun s => (B s).card)
  have eq : (∑ s ∈ S,(B s).card^2) = inc H X A f+2*(S.sigma T).card := by
    simp_rw [sq_count]
    simp only [sum_add_distrib,←mul_sum,inc,triples,card_sigma,S,B,T]
  have inj : (S.sigma T).card ≤ inc (H ×ˢ Icc 1 N) X A (next f) := by
    let F (p : (s : ι × ℕ) × (ℕ × ℕ)) : (s : (ι × ℕ) × ℕ) × ℕ :=
      ⟨((p.1.1,p.2.2-p.2.1),p.1.2+f p.1.1 p.2.1),p.2.1⟩
    apply card_le_card_of_injOn F
    · intro p hp
      obtain ⟨hha, hxy⟩ := mem_sigma.mp hp
      obtain ⟨hh,ha⟩ := mem_product.mp hha
      obtain ⟨hxb,hl⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hxb
      obtain ⟨hx,hxa⟩ := mem_filter.mp hx
      obtain ⟨hy,hya⟩ := mem_filter.mp hy
      have hN := hX _ hy
      have he : p.2.1+(p.2.2-p.2.1)=p.2.2 := by omega
      have hmono := hf _ hh hl.le
      apply mem_sigma.mpr
      refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨hh,mem_Icc.mpr ⟨by dsimp [F];omega,by dsimp [F];omega⟩⟩,hxa⟩,?_⟩
      apply mem_filter.mpr;refine ⟨hx,?_⟩
      dsimp [F,next];rw [he]
      rw [show p.1.2+f p.1.1 p.2.1+(f p.1.1 p.2.2-f p.1.1 p.2.1)=p.1.2+f p.1.1 p.2.2 by omega]
      exact hya
    · rintro ⟨⟨i,a⟩,x,y⟩ hp ⟨⟨j,b⟩,u,v⟩ hq he
      have hb := (mem_filter.mp (mem_sigma.mp hp).2).2
      have hc := (mem_filter.mp (mem_sigma.mp hq).2).2
      have hij : i=j := congrArg (fun z => z.1.1.1) he
      have hdiff : y-x=v-u := congrArg (fun z => z.1.1.2) he
      have hval : a+f i x=b+f j u := congrArg (fun z => z.1.2) he
      have hxu : x=u := congrArg (fun z => z.2) he
      subst j u
      have hab : a=b := by omega
      have hyv : y=v := by dsimp at hb hc;omega
      subst b v;rfl
  rw [eq] at hc
  apply hc.trans
  rw [show S.card=H.card*A.card from card_product ..]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ inj) _)

end KawadaWooley.QuarticDavenport

noncomputable section
namespace KawadaWooley.QuarticDavenport

private lemma split_step {m u v : ℝ} (h : 0 ≤ m) (hm : m^2 ≤ u*(m+2*v)) :
    m ≤ 2*u ∨ m^2 ≤ 4*u*v := by
  by_cases hmu : m ≤ 2*u
  · exact Or.inl hmu
  · right
    have hx : 0 ≤ m*(m-2*u) := mul_nonneg h (by linarith)
    nlinarith

/-- The two Cauchy recurrences close if H² ≤ X and H³|A| ≤ X³,
up to constant factors handled by enlarging X. -/
theorem endpoint_algebra {m₁ m₂ m₃ H N A D X : ℝ}
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (_h₃ : 0 ≤ m₃)
    (hH : 0 ≤ H) (hN : 0 ≤ N) (hA : 0 ≤ A) (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hH₁ : H ≤ X) (hH₂ : H^2*N ≤ X^2) (hH₃ : H^3*N*A ≤ X^4)
    (hc₁ : m₁^2 ≤ H*A*(m₁+2*m₂))
    (hc₂ : m₂^2 ≤ H*N*A*(m₂+2*m₃))
    (hc₃ : m₃ ≤ A^2*D^3) : m₁ ≤ 4*X*A*D := by
  obtain ha|ha := split_step h₁ hc₁
  · calc
      m₁ ≤ 2*(H*A) := ha
      _ ≤ 4*X*A*D := by
        have hd : 1 ≤ D := hD
        calc
          _ = 2*H*A*1 := by ring
          _ ≤ 4*X*A*1 := by gcongr; norm_num
          _ ≤ _ := by gcongr
  obtain hb|hb := split_step h₂ hc₂
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      m₁^2 ≤ 4*(H*A)*m₂ := ha
      _ ≤ 4*(H*A)*(2*(H*N*A)) := by gcongr
      _ = 8*(H^2*N)*A^2 := by ring
      _ ≤ 8*X^2*A^2 := by gcongr
      _ ≤ (4*X*A*D)^2 := by
        rw [show (4*X*A*D)^2=16*X^2*A^2*D^2 by ring]
        conv_lhs => rw [←mul_one (8*X^2*A^2)]
        gcongr <;> nlinarith
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  calc
    m₁^4 = (m₁^2)^2 := by ring
    _ ≤ (4*(H*A)*m₂)^2 := by gcongr
    _ = 16*H^2*A^2*m₂^2 := by ring
    _ ≤ 16*H^2*A^2*(4*(H*N*A)*m₃) := by gcongr
    _ ≤ 16*H^2*A^2*(4*(H*N*A)*(A^2*D^3)) := by gcongr
    _ = 64*(H^3*N*A)*A^4*D^3 := by ring
    _ ≤ 64*X^4*A^4*D^3 := by gcongr
    _ ≤ (4*X*A*D)^4 := by
      rw [show (4*X*A*D)^4=256*X^4*A^4*D^3*D by ring]
      conv_lhs => rw [←mul_one (64*X^4*A^4*D^3)]
      gcongr; nlinarith

end KawadaWooley.QuarticDavenport

noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset
open scoped Classical

def d₁ (h x : ℕ) := 4*h*x^3+6*h^2*x^2+4*h^3*x+h^4
def d₂ (p : ℕ × ℕ) (x : ℕ) :=
  12*p.1*p.2*x^2+12*p.1*p.2*(p.1+p.2)*x+2*p.1*p.2*(2*p.1^2+3*p.1*p.2+2*p.2^2)
def d₃ (p : (ℕ × ℕ) × ℕ) (x : ℕ) :=
  12*p.1.1*p.1.2*p.2*(2*x+p.1.1+p.1.2+p.2)

theorem d₁_eq (h x : ℕ) : (x+h)^4=x^4+d₁ h x := by unfold d₁;ring
theorem next_d₁ : next d₁=d₂ := by
  funext p x
  apply Nat.sub_eq_of_eq_add
  unfold d₁ d₂
  ring

theorem next_d₂ : next d₂=d₃ := by
  funext p x
  apply Nat.sub_eq_of_eq_add
  unfold d₂ d₃
  ring

theorem monotone_d₁ (h : ℕ) : Monotone (d₁ h) := by
  intro x y hxy;unfold d₁;gcongr
theorem monotone_d₂ (h : ℕ × ℕ) : Monotone (d₂ h) := by
  intro x y hxy;unfold d₂;gcongr

private def divTriples (ab : ℕ × ℕ) :=
  let D := (ab.2-ab.1).divisors
  (D ×ˢ D) ×ˢ D

/-- The third quartic difference has at most τ(d)^3 representations at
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
      have hz' : d₃ ((h,k),l) x ≠ 0 := by unfold d₃;dsimp;positivity
      apply mem_sigma.mpr
      refine ⟨mem_product.mpr ⟨ha,(mem_filter.mp hx).2⟩,?_⟩
      change ((h,k),l) ∈ divTriples (a,a+d₃ ((h,k),l) x)
      simp only [divTriples,Nat.add_sub_cancel_left,mem_product,Nat.mem_divisors,hz',ne_eq,
        not_false_eq_true,and_true]
      dsimp [d₃]
      constructor
      · constructor
        · exact ⟨12*k*l*(2*x+h+k+l),by ring⟩
        · exact ⟨12*h*l*(2*x+h+k+l),by ring⟩
      · exact ⟨12*h*k*(2*x+h+k+l),by ring⟩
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
      have hp' : 0 < 12*u.1.1*u.1.2*u.2 := by positivity
      have hl' := Nat.eq_of_mul_eq_mul_left hp' (show d₃ u x=d₃ u y by omega)
      have hxy : x=y := by omega
      subst y;rfl
  apply hc.trans_eq
  simp only [S,card_sigma,divTriples,card_product,pow_succ,pow_zero,one_mul]

end KawadaWooley.QuarticDavenport

noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset
open scoped Classical

def energyPairs (X A : Finset ℕ) :=
  ((X ×ˢ A) ×ˢ (X ×ˢ A)).filter (fun z =>
    z.1.1^4+z.1.2=z.2.1^4+z.2.2)

theorem energy_count (X A : Finset ℕ) (H : ℕ)
    (hH : ∀ x ∈ X, ∀ y ∈ X, ∀ a ∈ A, ∀ b ∈ A,
      x < y → x^4+a=y^4+b → y-x ≤ H) :
    (energyPairs X A).card ≤ X.card*A.card+2*inc (Icc 1 H) X A d₁ := by
  let E := energyPairs X A
  let U := E.filter (fun z => z.1.1 < z.2.1)
  let D := (X ×ˢ A).image (fun p => (p,p))
  have hsub : E ⊆ D ∪ U ∪ U.image Prod.swap := by
    rintro ⟨⟨x,a⟩,y,b⟩ hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hxa,hyb⟩ := mem_product.mp hz
    rcases lt_trichotomy x y with h|h|h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hxa,hyb⟩,he⟩,h⟩))
    · subst y
      have hab : a=b := by dsimp at he;omega
      subst b
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,hxa,rfl⟩))
    · apply mem_union_right _
      exact mem_image.mpr ⟨((y,b),(x,a)),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hyb,hxa⟩,he.symm⟩,h⟩,rfl⟩
  have hU : U.card ≤ inc (Icc 1 H) X A d₁ := by
    let F (z : (ℕ × ℕ) × (ℕ × ℕ)) : (s : ℕ × ℕ) × ℕ := ⟨(z.2.1-z.1.1,z.2.2),z.1.1⟩
    apply card_le_card_of_injOn F
    · rintro ⟨⟨x,a⟩,y,b⟩ hz
      obtain ⟨hz,hxy⟩ := mem_filter.mp hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hxa,hyb⟩ := mem_product.mp hz
      obtain ⟨hx,ha⟩ := mem_product.mp hxa
      obtain ⟨hy,hb⟩ := mem_product.mp hyb
      have hh := hH _ hx _ hy _ ha _ hb hxy he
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
      have heq := (mem_filter.mp (mem_filter.mp hz).1).2
      have heq' := (mem_filter.mp (mem_filter.mp hw).1).2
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

end KawadaWooley.QuarticDavenport

noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset
open scoped Classical

/-- An unweighted support form of Vaughan's terminal mean. D bounds τ(d)
on positive differences of two elements of the tail support. -/
theorem support_energy (S A : Finset ℕ) (H N : ℕ) (D X : ℝ)
    (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ A, ∀ b ∈ A,
      x < y → x^4+a=y^4+b → y-x ≤ H)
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

end KawadaWooley.QuarticDavenport

noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset QuarticRanges QuarticDifference
open AnalyticNumberTheory.ExponentialSums (card_divisors_le_rpow)
open scoped Classical

def sum₂ (p : ℕ × ℕ) := p.1^4+p.2^4
def sums₂ (Y : ℝ) := (dyadic Y ×ˢ dyadic Y).image sum₂

private theorem dyadic_mem {P : ℝ} (hp : 1 ≤ P) {x : ℕ} (hx : x ∈ dyadic P) :
    P ≤ (x:ℝ) ∧ (x:ℝ) ≤ 2*P := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hx
  exact ⟨(Nat.lt_of_floor_lt hl).le,(Nat.le_floor_iff (by linarith : 0 ≤ 2*P)).mp hr⟩

private theorem support_bound {Y : ℝ} (hY : 1 ≤ Y) :
    ((sums₂ Y).card:ℝ) ≤ 4*Y^2 := by
  have hc : (sums₂ Y).card ≤ (dyadic Y).card*(dyadic Y).card := by
    simpa only [sums₂,card_product] using (card_image_le (s := dyadic Y ×ˢ dyadic Y) (f := sum₂))
  calc
    ((sums₂ Y).card:ℝ) ≤ ((dyadic Y).card:ℝ)^2 := by exact_mod_cast hc.trans_eq (sq _).symm
    _ ≤ (2*Y)^2 := pow_le_pow_left₀ (by positivity : 0 ≤ ((dyadic Y).card:ℝ)) (dyadic_card_bounds hY).2 _
    _ = _ := by ring

theorem sum_bound {Y : ℝ} (hY : 1 ≤ Y) {a : ℕ} (ha : a ∈ sums₂ Y) :
    (a:ℝ) ≤ 32*Y^4 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (p.1:ℝ)) (dyadic_mem hY hx).2 4
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (p.2:ℝ)) (dyadic_mem hY hy).2 4
  unfold sum₂
  push_cast
  linarith

/-- Vaughan's double Cauchy estimate for distinct support values at the
terminal quartic ranges (1,6/7,6/7). -/
theorem terminal_support {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
      ((energyPairs (dyadic P) (sums₂ (P^(6/7:ℝ)))).card:ℝ) ≤ C*P^(19/7+ε) := by
  obtain ⟨C,hC,hdiv⟩ := card_divisors_le_rpow (show 0 < ε/4 by positivity)
  let K := max 1 (C*32^(ε/4))
  refine ⟨576*K,by dsimp [K];positivity,?_⟩
  intro P hP
  have hp : 0 < P := by linarith
  let Y := P^(6/7:ℝ)
  let A := sums₂ Y
  let H := ⌊8*P^(3/7:ℝ)⌋₊
  let N := ⌊2*P⌋₊
  let D := K*P^ε
  have hY : 1 ≤ Y := Real.one_le_rpow hP (by norm_num)
  have hYP : Y ≤ P := by
    dsimp [Y];simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP (show (6/7:ℝ) ≤ 1 by norm_num)
  have hK : 1 ≤ K := le_max_left ..
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hP hε.le)
  have hH : (H:ℝ) ≤ 8*P^(3/7:ℝ) := Nat.floor_le (by positivity)
  have hN : (N:ℝ) ≤ 2*P := Nat.floor_le (by positivity)
  have hA : (A.card:ℝ) ≤ 4*Y^2 := support_bound hY
  have hHpow (n : ℕ) : (P^(3/7:ℝ))^n = P^(3/7*(n:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
  have hYpow (n : ℕ) : Y^n=P^(6/7*(n:ℝ)) := by
    dsimp [Y];rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
  have hpXY : P^3*P^(3/7:ℝ)=Y^4 := by
    rw [hYpow,←Real.rpow_natCast P 3,←Real.rpow_add hp];norm_num
  have hgap : ∀ x ∈ dyadic P, ∀ y ∈ dyadic P, ∀ a ∈ A, ∀ b ∈ A,
      x<y → x^4+a=y^4+b → y-x≤H := by
    intro x hx y hy a ha b hb hxy he
    have hxr := (dyadic_mem hP hx).1
    have hyr := (dyadic_mem hP hy).1
    have hxy' : (x:ℝ) ≤ y := by exact_mod_cast hxy.le
    have hsp := quartic_spacing hp.le hyr hxr
    rw [abs_of_nonneg (sub_nonneg.mpr hxy'),abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hxy' 4))] at hsp
    have ha' : (a:ℝ) ≤ 32*Y^4 := sum_bound hY ha
    have he' : (x:ℝ)^4+a=(y:ℝ)^4+b := by exact_mod_cast he
    apply Nat.le_floor
    rw [Nat.cast_sub hxy.le]
    apply le_of_mul_le_mul_left (a := 4*P^3) _ (by positivity)
    nlinarith [hpXY,show 0 ≤ (b:ℝ) by positivity]
  have hτ : ∀ a ∈ A, ∀ b ∈ A, ((b-a).divisors.card:ℝ) ≤ D := by
    intro a ha b hb
    by_cases he : b-a=0
    · simp [he];linarith
    have ht := hdiv (b-a) (Nat.pos_of_ne_zero he)
    have hba : ((b-a:ℕ):ℝ) ≤ 32*P^4 := by
      calc
        _ ≤ (b:ℝ) := by exact_mod_cast Nat.sub_le b a
        _ ≤ 32*Y^4 := sum_bound hY hb
        _ ≤ 32*P^4 := by gcongr
    calc
      ((b-a).divisors.card:ℝ) ≤ C*((b-a:ℕ):ℝ)^(ε/4) := ht
      _ ≤ C*(32*P^4)^(ε/4) := by gcongr
      _ = (C*32^(ε/4))*P^ε := by
        rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast P 4,←Real.rpow_mul hp.le]
        norm_num only [Nat.cast_ofNat]
        rw [show (4:ℝ)*(ε/4)=ε by ring]
        ring
      _ ≤ D := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hlim₂ : (H:ℝ)^2*N ≤ (16*P)^2 := by
    calc
      _ ≤ (8*P^(3/7:ℝ))^2*(2*P) := by gcongr
      _ = 128*P^(6/7:ℝ)*P := by rw [mul_pow,hHpow];norm_num;ring
      _ ≤ 128*P*P := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg P]
  have hlim₃ : (H:ℝ)^3*N*A.card ≤ (16*P)^4 := by
    calc
      _ ≤ (8*P^(3/7:ℝ))^3*(2*P)*(4*Y^2) := by gcongr
      _ = 4096*(P^(9/7:ℝ)*P^(12/7:ℝ))*P := by rw [mul_pow,hHpow,hYpow];norm_num;ring
      _ = 4096*P^3*P := by rw [←Real.rpow_add hp];norm_num
      _ ≤ _ := by nlinarith [show 0 ≤ P^4 by positivity]
  have hm := support_energy (dyadic P) A H N D (16*P) hD (by linarith) hgap
    (fun x hx => (mem_Ioc.mp hx).2) ((dyadic_card_bounds hP).2.trans (by linarith))
    (show (H:ℝ) ≤ 16*P by
      calc _ ≤ 8*P^(3/7:ℝ) := hH
           _ ≤ 8*P^1 := by rw [←Real.rpow_natCast];gcongr; norm_num
           _ ≤ _ := by linarith) hlim₂ hlim₃ hτ
  calc
    _ ≤ 9*(16*P)*A.card*D := hm
    _ ≤ 9*(16*P)*(4*Y^2)*D := by gcongr
    _ = 576*K*P^(19/7+ε) := by
      dsimp [D];rw [hYpow,Real.rpow_add hp];norm_num
      rw [show (19/7:ℝ)=1+12/7 by norm_num,Real.rpow_add hp,Real.rpow_one]
      ring

end KawadaWooley.QuarticDavenport
