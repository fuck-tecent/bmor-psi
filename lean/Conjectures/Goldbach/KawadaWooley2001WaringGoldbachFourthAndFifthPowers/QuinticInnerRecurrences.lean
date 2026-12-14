import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDavenportCount
import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticFourthStep
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticSpectralWeights
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticPrefixRanges

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset
open QuarticDavenport (inc next collision_step)
open scoped Classical

def Δ₄ (p : ((ℕ × ℕ) × ℕ) × ℕ) (x : ℕ) :=
  let h := p.1.1.1
  let k := p.1.1.2
  let l := p.1.2
  let m := p.2
  60*h*k*l*m*(2*x+h+k+l+m)

theorem next_three : next d₃=Δ₄ := by
  funext p x
  apply Nat.sub_eq_of_eq_add
  dsimp [d₃,thirdFactor,Δ₄]
  ring

theorem monotone_three (p : (ℕ × ℕ) × ℕ) : Monotone (d₃ p) := by
  intro x y hxy;dsimp [d₃,thirdFactor];gcongr

private def divisorQuadruples (ab : ℕ × ℕ) :=
  let D := (ab.2-ab.1).divisors
  ((D ×ˢ D) ×ˢ D) ×ˢ D

/-- For a nonzero difference each of the four positive shifts divides it.
Once they are fixed the fourth difference determines the base point. -/
theorem fourth_count (H N : ℕ) (X A : Finset ℕ) :
    inc (((Icc 1 H ×ˢ Icc 1 N) ×ˢ Icc 1 N) ×ˢ Icc 1 N) X A Δ₄ ≤
      ∑ ab ∈ A ×ˢ A, (ab.2-ab.1).divisors.card ^ 4 := by
  classical
  let S := (A ×ˢ A).sigma divisorQuadruples
  let F (z : (s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) :
      (v : ℕ × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) := ⟨(z.1.2,z.1.2+Δ₄ z.1.1 z.2),z.1.1⟩
  have hc : inc (((Icc 1 H ×ˢ Icc 1 N) ×ˢ Icc 1 N) ×ˢ Icc 1 N) X A Δ₄ ≤ S.card := by
    apply card_le_card_of_injOn F
    · rintro ⟨⟨⟨⟨⟨h,k⟩,l⟩,m⟩,a⟩,x⟩ hz
      obtain ⟨hha,hx⟩ := mem_sigma.mp hz
      obtain ⟨hh,ha⟩ := mem_product.mp hha
      obtain ⟨hh,hm⟩ := mem_product.mp hh
      obtain ⟨hh,hl⟩ := mem_product.mp hh
      obtain ⟨hh,hk⟩ := mem_product.mp hh
      have hp := (mem_Icc.mp hh).1
      have kp := (mem_Icc.mp hk).1
      have lp := (mem_Icc.mp hl).1
      have mp := (mem_Icc.mp hm).1
      have hn : Δ₄ (((h,k),l),m) x ≠ 0 := by dsimp [Δ₄];positivity
      apply mem_sigma.mpr
      refine ⟨mem_product.mpr ⟨ha,(mem_filter.mp hx).2⟩,?_⟩
      change (((h,k),l),m) ∈ divisorQuadruples (a,a+Δ₄ (((h,k),l),m) x)
      simp only [divisorQuadruples,Nat.add_sub_cancel_left,mem_product,Nat.mem_divisors,
        hn,ne_eq,not_false_eq_true,and_true]
      dsimp [Δ₄]
      refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
      · exact ⟨60*k*l*m*(2*x+h+k+l+m),by ring⟩
      · exact ⟨60*h*l*m*(2*x+h+k+l+m),by ring⟩
      · exact ⟨60*h*k*m*(2*x+h+k+l+m),by ring⟩
      · exact ⟨60*h*k*l*(2*x+h+k+l+m),by ring⟩
    · rintro ⟨⟨u,a⟩,x⟩ hz ⟨⟨v,b⟩,y⟩ hv he
      have huv : u=v := congrArg (fun z => z.2) he
      have hab : a=b := congrArg (fun z => z.1.1) he
      subst v b
      have he' : a+Δ₄ u x=a+Δ₄ u y := congrArg (fun z => z.1.2) he
      obtain ⟨hh,hm⟩ := mem_product.mp (mem_product.mp (mem_sigma.mp hz).1).1
      obtain ⟨hh,hl⟩ := mem_product.mp hh
      obtain ⟨hh,hk⟩ := mem_product.mp hh
      have hp := (mem_Icc.mp hh).1
      have kp := (mem_Icc.mp hk).1
      have lp := (mem_Icc.mp hl).1
      have mp := (mem_Icc.mp hm).1
      have hpos : 0 < 60*u.1.1.1*u.1.1.2*u.1.2*u.2 := by positivity
      have he'' := Nat.eq_of_mul_eq_mul_left hpos (show Δ₄ u x=Δ₄ u y by omega)
      have hxy : x=y := by omega
      subst y;rfl
  apply hc.trans_eq
  simp only [S,card_sigma,divisorQuadruples,card_product,pow_succ,pow_zero,one_mul]

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport

private theorem split_collision {m u v : ℝ} (h : 0 ≤ m) (hm : m^2 ≤ u*(m+2*v)) :
    m ≤ 2*u ∨ m^2 ≤ 4*u*v := by
  by_cases hmu : m ≤ 2*u
  · exact Or.inl hmu
  · right
    nlinarith only [hm,mul_nonneg h (show 0 ≤ m-2*u by linarith)]

/-- The three Cauchy steps in Vaughan (1986), Lemma 4, for fifth powers.
H bounds the first shift and N bounds the other three shifts. -/
theorem three_collisions {a b c d H N A D X : ℝ}
    (ha : 0≤ a) (hb : 0≤ b) (hc : 0≤ c)
    (hH : 0≤ H) (hN : 0≤ N) (hA : 0≤ A) (hD : 1≤ D) (hX : 1≤ X)
    (h₁ : H≤ X) (h₂ : H^2*N≤ X^2) (h₃ : H^4*N^3≤ X^4) (h₄ : H^7*N^4*A≤ X^8)
    (ca : a^2 ≤ H*A*(a+2*b)) (cb : b^2 ≤ H*N*A*(b+2*c))
    (cc : c^2 ≤ H*N^2*A*(c+2*d)) (cd : d≤ A^2*D^4) :
    a≤4*X*A*D := by
  have hD0 : 0≤ D := by linarith
  have hX0 : 0≤ X := by linarith
  have hx : 4*X*A ≤ 4*X*A*D := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hD (show 0 ≤ 4*X*A by positivity)
  obtain h|a₂ := split_collision ha ca
  · apply le_trans _ hx
    calc
      _ ≤ 2*(H*A) := h
      _ ≤ 2*(X*A) := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg hX0 hA]
  obtain h|b₂ := split_collision hb cb
  · apply le_trans _ hx
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      a^2 ≤ 4*(H*A)*b := a₂
      _ ≤ 4*(H*A)*(2*(H*N*A)) := by gcongr
      _ = 8*(H^2*N)*A^2 := by ring
      _ ≤ 8*X^2*A^2 := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg (X*A)]
  have a₄ : a^4 ≤ 64*H^3*N*A^3*c := by
    calc
      a^4 = (a^2)^2 := by ring
      _ ≤ (4*(H*A)*b)^2 := by gcongr
      _ = 16*(H*A)^2*b^2 := by ring
      _ ≤ 16*(H*A)^2*(4*(H*N*A)*c) := by gcongr
      _ = _ := by ring
  obtain h|c₂ := split_collision hc cc
  · apply le_trans _ hx
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    calc
      a^4 ≤ 64*H^3*N*A^3*c := a₄
      _ ≤ 64*H^3*N*A^3*(2*(H*N^2*A)) := by gcongr
      _ = 128*(H^4*N^3)*A^4 := by ring
      _ ≤ 128*X^4*A^4 := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg ((X*A)^2)]
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
  calc
    a^8 = (a^4)^2 := by ring
    _ ≤ (64*H^3*N*A^3*c)^2 := by gcongr
    _ = (64*H^3*N*A^3)^2*c^2 := by ring
    _ ≤ (64*H^3*N*A^3)^2*(4*(H*N^2*A)*d) := by gcongr
    _ ≤ (64*H^3*N*A^3)^2*(4*(H*N^2*A)*(A^2*D^4)) := by gcongr
    _ = 16384*(H^7*N^4*A)*A^8*D^4 := by ring
    _ ≤ 16384*X^8*A^8*D^4 := by gcongr
    _ ≤ 65536*X^8*A^8*D^8 := by
      gcongr <;> norm_num
    _ = _ := by ring

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset
open QuarticDavenport (inc next collision_step weighted_from_subsupports)
open scoped Classical

theorem iterated_support_energy (S A : Finset ℕ) (H N : ℕ) (D X : ℝ)
    (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ A, ∀ b ∈ A,
      x < y → x^5+a=y^5+b → y-x ≤ H)
    (hN : ∀ x ∈ S, x ≤ N)
    (hS : (S.card:ℝ) ≤ X)
    (hH₁ : (H:ℝ) ≤ X)
    (hH₂ : (H:ℝ)^2*N ≤ X^2)
    (hH₃ : (H:ℝ)^4*N^3 ≤ X^4)
    (hH₄ : (H:ℝ)^7*N^4*A.card ≤ X^8)
    (hτ : ∀ a ∈ A, ∀ b ∈ A, ((b-a).divisors.card:ℝ) ≤ D) :
    ((energyPairs S A).card:ℝ) ≤ 9*X*A.card*D := by
  let m₁ := inc (Icc 1 H) S A d₁
  let m₂ := inc (Icc 1 H ×ˢ Icc 1 N) S A d₂
  let m₃ := inc ((Icc 1 H ×ˢ Icc 1 N) ×ˢ Icc 1 N) S A d₃
  let m₄ := inc (((Icc 1 H ×ˢ Icc 1 N) ×ˢ Icc 1 N) ×ˢ Icc 1 N) S A Δ₄
  have hc₁ : m₁^2 ≤ H*A.card*(m₁+2*m₂) := by
    simpa only [m₁,m₂,Nat.card_Icc,Nat.add_sub_cancel,next_d₁] using
      collision_step (Icc 1 H) S A d₁ N hN (fun i _ => monotone_d₁ i)
  have hc₂ : m₂^2 ≤ H*N*A.card*(m₂+2*m₃) := by
    simpa only [m₂,m₃,card_product,Nat.card_Icc,Nat.add_sub_cancel,next_d₂] using
      collision_step (Icc 1 H ×ˢ Icc 1 N) S A d₂ N hN (fun i _ => monotone_d₂ i)
  have hc₃ : m₃^2 ≤ H*N^2*A.card*(m₃+2*m₄) := by
    simpa only [m₃,m₄,sq,card_product,Nat.card_Icc,Nat.add_sub_cancel,next_three,mul_assoc] using
      collision_step ((Icc 1 H ×ˢ Icc 1 N) ×ˢ Icc 1 N) S A d₃ N hN (fun i _ => monotone_three i)
  have hc₄ : (m₄:ℝ) ≤ (A.card:ℝ)^2*D^4 := by
    have ht := fourth_count H N S A
    calc
      _ ≤ ((∑ ab ∈ A ×ˢ A,(ab.2-ab.1).divisors.card^4 : ℕ):ℝ) := by exact_mod_cast ht
      _ = ∑ ab ∈ A ×ˢ A, ((ab.2-ab.1).divisors.card:ℝ)^4 := by simp only [Nat.cast_sum,Nat.cast_pow]
      _ ≤ ∑ _ ∈ A ×ˢ A,D^4 := by
        apply sum_le_sum;intro ab hab
        exact pow_le_pow_left₀ (by positivity) (hτ _ (mem_product.mp hab).1 _ (mem_product.mp hab).2) _
      _ = _ := by simp [sq]
  have hM := three_collisions (a := (m₁:ℝ)) (b := (m₂:ℝ)) (c := (m₃:ℝ)) (d := (m₄:ℝ))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hD hX hH₁ hH₂ hH₃ hH₄ (by exact_mod_cast hc₁) (by exact_mod_cast hc₂) (by exact_mod_cast hc₃) hc₄
  have he := energy_count S A H hgap
  calc
    ((energyPairs S A).card:ℝ) ≤ (S.card:ℝ)*A.card+2*m₁ := by exact_mod_cast he
    _ ≤ X*A.card+2*(4*X*A.card*D) := by gcongr
    _ ≤ 9*X*A.card*D := by nlinarith [mul_nonneg (show 0 ≤ X*A.card by positivity) (sub_nonneg.mpr hD)]

def total (p : ℕ × ℕ) := p.1^5+p.2
def slice (X A : Finset ℕ) (t : ℕ) := (X ×ˢ A).filter (fun p => total p=t)
def kernel (X : Finset ℕ) (t a : ℕ) : ℝ := (X.filter (fun x => x^5+a=t)).card

private theorem slice_card (X A : Finset ℕ) (t : ℕ) :
    ((slice X A t).card:ℝ)=∑ a ∈ A,kernel X t a := by
  classical
  have hm : ∀ p ∈ slice X A t, p.2 ∈ A := fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro a ha
  congr 1
  apply card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    obtain ⟨hx,_⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨hx,he ▸ ht⟩
  · intro p hp q hq he
    exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact ⟨(x,a),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,ha⟩,ht⟩,rfl⟩,rfl⟩

/-- Parseval's finite counting identity, written as a positive matrix in
the tail coefficients. -/
theorem support_energy_eq (X A V : Finset ℕ) (hV : ∀ p ∈ X ×ˢ A, total p ∈ V) :
    (∑ t ∈ V,(∑ a ∈ A,kernel X t a)^2)=((energyPairs X A).card:ℝ) := by
  let E := energyPairs X A
  have hm : ∀ p ∈ E, total p.1 ∈ V := fun _ hp =>
    hV _ (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro t ht
  rw [←slice_card]
  have he : E.filter (fun p => total p.1=t)=(slice X A t) ×ˢ (slice X A t) := by
    ext p
    constructor
    · intro h
      obtain ⟨hz,ht⟩ := mem_filter.mp h
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      have he' : total p.1=total p.2 := he
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,ht⟩,mem_filter.mpr ⟨hy,he'.symm.trans ht⟩⟩
    · intro h
      obtain ⟨hx,hy⟩ := mem_product.mp h
      obtain ⟨hx,ht⟩ := mem_filter.mp hx
      obtain ⟨hy,ht'⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ht.trans ht'.symm⟩,ht⟩
  rw [he,card_product,Nat.cast_mul,sq]

theorem weighted_support_energy (S A V : Finset ℕ) (H N : ℕ) (D X : ℝ)
    (M : ℕ) (w : ℕ → ℕ)
    (hV : ∀ p ∈ S ×ˢ A, total p ∈ V)
    (hw : ∀ a ∈ A, 1 ≤ w a ∧ w a ≤ M)
    (hD : 1 ≤ D) (hX : 1 ≤ X)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ A, ∀ b ∈ A,
      x < y → x^5+a=y^5+b → y-x ≤ H)
    (hN : ∀ x ∈ S, x ≤ N)
    (hS : (S.card:ℝ) ≤ X) (hH₁ : (H:ℝ) ≤ X)
    (hH₂ : (H:ℝ)^2*N ≤ X^2) (hH₃ : (H:ℝ)^4*N^3 ≤ X^4) (hH₄ : (H:ℝ)^7*N^4*A.card ≤ X^8)
    (hτ : ∀ a ∈ A, ∀ b ∈ A, ((b-a).divisors.card:ℝ) ≤ D) :
    (∑ t ∈ V,(∑ a ∈ A,kernel S t a*(w a:ℝ))^2) ≤
      4*(Nat.log 2 M+1:ℕ)*(9*X*D)*(∑ a ∈ A,(w a:ℝ)^2) := by
  apply weighted_from_subsupports _ _ _ _ _ _ (by positivity)
    (fun t _ a _ => by unfold kernel;positivity) hw
  intro B hB
  have hV' : ∀ p ∈ S ×ˢ B, total p ∈ V := fun p hp =>
    hV _ (mem_product.mpr ⟨(mem_product.mp hp).1,hB (mem_product.mp hp).2⟩)
  rw [support_energy_eq _ _ _ hV']
  have hB' : (B.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card hB
  have hb := iterated_support_energy S B H N D X hD hX
    (fun x hx y hy a ha b hb => hgap x hx y hy a (hB ha) b (hB hb)) hN hS hH₁ hH₂ hH₃
    ((mul_le_mul_of_nonneg_left hB' (by positivity)).trans hH₄)
    (fun a ha b hb => hτ a (hB ha) b (hB hb))
  linarith

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset QuarticRanges
open AnalyticNumberTheory.ExponentialSums (card_divisors_le_rpow)
open scoped Classical

/-- The j=3 case of Vaughan's Lemma 4, with exact endpoint inequalities.
The two deepest transitions of Kawada–Wooley have t+7ν=4. -/
theorem weighted_fifth_step {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P ν t : ℝ), 1 ≤ P → 0 ≤ ν → ν ≤ 1/4 → 7*ν+t ≤ 4 →
      ∀ (A V : Finset ℕ) (w : ℕ → ℕ) (M : ℕ),
      (∀ p ∈ dyadic P ×ˢ A, total p ∈ V) →
      (∀ a ∈ A,1 ≤ w a ∧ w a ≤ M) → (M:ℝ) ≤ 8*(P^2)^3 →
      (A.card:ℝ) ≤ 256*P^t → (∀ a ∈ A, (a:ℝ) ≤ 256*P^(4+ν)) →
      (∑ t ∈ V,(∑ a ∈ A,kernel (dyadic P) t a*(w a:ℝ))^2) ≤
        C*P^(1+ε)*(∑ a ∈ A,(w a:ℝ)^2) := by
  obtain ⟨B,hB,hdiv⟩ := card_divisors_le_rpow (show 0 < ε/10 by positivity)
  let K := max 1 (B*256^(ε/10))
  let L := 1+(8+3/(ε/4))/Real.log 2
  have hK : 1 ≤ K := le_max_left ..
  have hL : 0 < L := by dsimp [L];positivity
  refine ⟨4*L*9*1024*K,by positivity,?_⟩
  intro P ν t hP hν hν' ht A V w M hV hw hM hA hspan
  have hp : 0 < P := zero_lt_one.trans_le hP
  let X := 1024*P
  let H := ⌊256*P^ν⌋₊
  let N := ⌊2*P⌋₊
  let D := K*P^(ε/2)
  have hX : 1 ≤ X := by dsimp [X];linarith
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hP (by positivity))
  have hH : (H:ℝ) ≤ 256*P^ν := Nat.floor_le (by positivity)
  have hN : (N:ℝ) ≤ 2*P := Nat.floor_le (by positivity)
  have normpow (m n : ℕ) : (P^ν)^m*P^n=P^(ν*m+n) := by
    rw [Real.rpow_add hp,Real.rpow_mul hp.le,Real.rpow_natCast,Real.rpow_natCast]
  have hgap : ∀ x ∈ dyadic P, ∀ y ∈ dyadic P, ∀ a ∈ A, ∀ b ∈ A,
      x < y → x^5+a=y^5+b → y-x ≤ H := by
    intro x hx y hy a ha b hb hxy he
    have hxr : P ≤ (x:ℝ) := (Nat.lt_of_floor_lt (mem_Ioc.mp hx).1).le
    have hd := d₁_eq (y-x) x
    rw [show x+(y-x)=y by omega] at hd
    have hnat : x^4*(y-x) ≤ d₁ (y-x) x := by
      unfold d₁;nlinarith only [Nat.zero_le ((y-x)*x^4),Nat.zero_le ((y-x)^2*x^3),
        Nat.zero_le ((y-x)^3*x^2),Nat.zero_le ((y-x)^4*x),Nat.zero_le ((y-x)^5)]
    have hb' : x^4*(y-x) ≤ a := by omega
    apply Nat.le_floor
    apply le_of_mul_le_mul_left (a := P^4) _ (by positivity)
    calc
      P^4*((y-x:ℕ):ℝ) ≤ (x:ℝ)^4*((y-x:ℕ):ℝ) := by gcongr
      _ ≤ (a:ℝ) := by exact_mod_cast hb'
      _ ≤ 256*P^(4+ν) := hspan a ha
      _ = _ := by rw [Real.rpow_add hp,← Real.rpow_natCast P 4];norm_num;ring
  have hτ : ∀ a ∈ A, ∀ b ∈ A, ((b-a).divisors.card:ℝ) ≤ D := by
    intro a ha b hb
    by_cases he : b-a=0
    · simp [he];linarith
    have hba : ((b-a:ℕ):ℝ) ≤ 256*P^5 := by
      calc
        _ ≤ (b:ℝ) := by exact_mod_cast Nat.sub_le b a
        _ ≤ 256*P^(4+ν) := hspan b hb
        _ ≤ _ := by rw [←Real.rpow_natCast P 5];gcongr;norm_num;linarith
    calc
      _ ≤ B*((b-a:ℕ):ℝ)^(ε/10) := hdiv _ (Nat.pos_of_ne_zero he)
      _ ≤ B*(256*P^5)^(ε/10) := by gcongr
      _ = (B*256^(ε/10))*P^(ε/2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast P 5,←Real.rpow_mul hp.le]
        norm_num only [Nat.cast_ofNat]
        rw [show (5:ℝ)*(ε/10)=ε/2 by ring];ring
      _ ≤ D := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hn₁ : (H:ℝ) ≤ X := by
    refine hH.trans ?_
    dsimp [X]
    exact mul_le_mul (by norm_num) ((Real.rpow_le_rpow_of_exponent_le hP (show ν ≤ 1 by linarith)).trans_eq (Real.rpow_one P)) (by positivity) (by norm_num)
  have hn₂ : (H:ℝ)^2*N ≤ X^2 := by
    calc
      _ ≤ (256*P^ν)^2*(2*P) := by gcongr
      _ = (256^2*2)*(P^ν)^2*P^1 := by ring
      _ = (256^2*2)*P^(ν*2+1) := by rw [mul_assoc,normpow];norm_num
      _ ≤ X^2 := by dsimp [X];rw [mul_pow,← Real.rpow_natCast P 2];gcongr <;> norm_num <;> linarith
  have hn₃ : (H:ℝ)^4*N^3 ≤ X^4 := by
    calc
      _ ≤ (256*P^ν)^4*(2*P)^3 := by gcongr
      _ = (256^4*2^3)*((P^ν)^4*P^3) := by ring
      _ = (256^4*2^3)*P^(ν*4+3) := by rw [normpow];norm_num
      _ ≤ X^4 := by dsimp [X];rw [mul_pow,← Real.rpow_natCast P 4];gcongr <;> norm_num <;> linarith
  have hn₄ : (H:ℝ)^7*N^4*A.card ≤ X^8 := by
    calc
      _ ≤ (256*P^ν)^7*(2*P)^4*(256*P^t) := by gcongr
      _ = (256^8*2^4)*(((P^ν)^7*P^4)*P^t) := by ring
      _ = (256^8*2^4)*P^(ν*7+4+t) := by rw [normpow,← Real.rpow_add hp];norm_num
      _ ≤ X^8 := by dsimp [X];rw [mul_pow,← Real.rpow_natCast P 8];gcongr <;> norm_num <;> linarith
  have hsc : ((dyadic P).card:ℝ) ≤ X := by
    apply (dyadic_card_bounds hP).2.trans;dsimp [X];linarith
  apply (weighted_support_energy (dyadic P) A V H N D X M w hV hw hD hX hgap
    (fun x hx => (mem_Ioc.mp hx).2) hsc hn₁ hn₂ hn₃ hn₄ hτ).trans
  have hj := QuarticDavenport.layer_bound (show 0<ε/4 by positivity) M (one_le_pow₀ hP (n := 2)) hM
  have hJ : ((Nat.log 2 M+1:ℕ):ℝ) ≤ L*P^(ε/2) := by
    apply hj.trans_eq
    dsimp only [L]
    congr 1
    rw [←Real.rpow_natCast P 2,←Real.rpow_mul hp.le]
    norm_num only [Nat.cast_ofNat];congr 1;ring
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 4*(L*P^(ε/2))*(9*X*D) := by gcongr
    _ = _ := by
      have he : P^(1+ε)=P*(P^(ε/2)*P^(ε/2)) := by
        rw [←Real.rpow_add hp,show ε/2+ε/2=ε by ring,Real.rpow_add hp,Real.rpow_one]
      rw [he];dsimp only [X,D];ring

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset MeasureTheory QuarticRanges KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

private theorem convolution_card {ι : Type*} (X : Finset ℕ) (S : Finset ι)
    (φ : ι → ℕ) (t : ℕ) :
    (((X ×ˢ S).filter (fun p => p.1^5+φ p.2=t)).card:ℝ) =
      ∑ a ∈ S.image φ, ((X.filter (fun x => x^5+a=t)).card:ℝ)*((S.filter (fun p => φ p=a)).card:ℝ) := by
  classical
  let E := (X ×ˢ S).filter fun p => p.1^5+φ p.2=t
  have hm : Set.MapsTo (fun p : ℕ × ι => φ p.2) E (S.image φ) := fun p hp =>
    mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).2
  change (E.card:ℝ)=_
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  have he : E.filter (fun p => φ p.2=a) =
      (X.filter (fun x => x^5+a=t)) ×ˢ (S.filter (fun x => φ x=a)) := by
    ext p
    simp only [E,mem_filter,mem_product]
    aesop
  rw [he,card_product,Nat.cast_mul]

theorem prepend_polynomial {ι : Type*} (X : Finset ℕ) (S : Finset ι) (φ : ι→ℕ) (α : ℝ) :
    genExpSum (fun _ => 1) (fun p : ℕ×ι => ((p.1^5+φ p.2:ℕ):ℤ)) (X ×ˢ S) α =
      genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^5) X α *
      genExpSum (fun _ => 1) (fun p => (φ p:ℤ)) S α := by
  simp only [genExpSum,sum_product,one_mul,Nat.cast_add,Nat.cast_pow,Int.cast_add,Int.cast_pow,
    Int.cast_natCast,mul_add,e_add,sum_mul_sum]

theorem box_fifth_phase {s : ℕ} (A : Fin s → Finset ℕ) (α : ℝ) :
    box A α = genExpSum (fun _ => 1) (fun x : Fin s → ℕ => ∑ i, (x i : ℤ)^5)
      (Fintype.piFinset A) α := by
  simp only [KawadaQuinticMoments.box, fifth, genExpSum, one_mul, prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  have h (J : Finset (Fin s)) :
      (∏ i ∈ J, e (α * (((x i : ℤ)^5 : ℤ) : ℝ))) = e (α * ((∑ i ∈ J, (x i : ℤ)^5 : ℤ) : ℝ)) := by
    induction J using Finset.induction_on with
    | empty => simp [e_zero]
    | insert j J hj ih => rw [prod_insert hj, sum_insert hj, Int.cast_add, mul_add, e_add, ih]
  exact h univ

/-- An unconditional one-step bound for the actual box integral. The two
numerical support hypotheses are the only data needed about its tail. -/
theorem fifth_box_step {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P ν t : ℝ), 1 ≤ P → 0 ≤ ν → ν ≤ 1/4 → 7*ν+t ≤ 4 →
      ∀ {s : ℕ} (A : Fin s → Finset ℕ),
      ((Fintype.piFinset A).card:ℝ) ≤ 8*(P^2)^3 →
      ((Fintype.piFinset A).card:ℝ) ≤ 256*P^t →
      (∀ z ∈ Fintype.piFinset A, ((∑ i, z i^5 : ℕ):ℝ) ≤ 256*P^(4+ν)) →
      moment (fun x => fifth (dyadic P) x*box A x) ≤ C*P^(1+ε)*moment (box A) := by
  obtain ⟨C,hC,hstep⟩ := weighted_fifth_step hε
  refine ⟨C,hC,?_⟩
  intro P ν t hP hν hν' ht s A hM hA hspan
  let S := Fintype.piFinset A
  let φ (z : Fin s → ℕ) := ∑ i, z i^5
  let B := S.image φ
  let V := (dyadic P ×ˢ B).image total
  let w (a : ℕ) := (S.filter (fun z => φ z=a)).card
  have hV : ∀ p ∈ dyadic P ×ˢ B, total p ∈ V := fun p hp => mem_image_of_mem _ hp
  have hw : ∀ a ∈ B, 1 ≤ w a ∧ w a ≤ S.card := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact ⟨card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩,card_filter_le ..⟩
  have hcol : (B.card:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast (card_image_le (s := S) (f := φ))
  have h := hstep P ν t hP hν hν' ht B V w S.card hV hw hM (hcol.trans hA) (by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact hspan z hz)
  have tail_phase (x : ℝ) : box A x = genExpSum (fun _ => 1) (fun z => (φ z:ℤ)) S x := by
    simpa only [φ,S,Nat.cast_sum,Nat.cast_pow] using box_fifth_phase A x
  have rhs : moment (box A) = ∑ a ∈ B,(w a:ℝ)^2 := by
    unfold moment
    simp_rw [tail_phase]
    exact QuarticDavenport.fiber_moment _ _ _ (fun z hz => mem_image_of_mem _ hz)
  rw [rhs]
  apply le_of_eq_of_le _ h
  let U := dyadic P ×ˢ S
  let ψ (p : ℕ × (Fin s → ℕ)) := p.1^5+φ p.2
  have hU : Set.MapsTo ψ U V := by
    intro p hp
    obtain ⟨hx,hz⟩ := mem_product.mp hp
    exact hV (p.1,φ p.2) (mem_product.mpr ⟨hx,mem_image_of_mem _ hz⟩)
  have lhs_phase (x : ℝ) :
      fifth (dyadic P) x*box A x=genExpSum (fun _ => 1) (fun z => (ψ z:ℤ)) U x := by
    rw [tail_phase];exact (prepend_polynomial _ _ _ _).symm
  unfold moment
  simp_rw [lhs_phase]
  rw [QuarticDavenport.fiber_moment _ _ _ hU]
  apply sum_congr rfl
  intro n _
  exact congrArg (fun b : ℝ => b^2) (convolution_card (dyadic P) S φ n)

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset Filter QuarticRanges KawadaQuinticMoments KawadaQuinticIntegral
open KawadaWooley.QuinticPruning (integerRanges)
open scoped Classical

/-- A uniform version on at most four tail boxes, stated in their exponents
relative to the outer scale. -/
theorem diminishing_box_step {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q ν : ℝ), 2 ≤ Q → 0 ≤ ν → ν ≤ 1/4 →
      ∀ {s : ℕ} (r : Fin s → ℝ), s ≤ 4 →
      (∀ i, 0 ≤ r i ∧ 5*r i ≤ 4+ν) → 7*ν+∑ i, r i ≤ 4 →
      let A := fun i => dyadic (Q^r i)
      moment (fun x => fifth (dyadic Q) x*box A x) ≤ C*Q^(1+ε)*moment (box A) := by
  obtain ⟨C,hC,hstep⟩ := fifth_box_step hε
  refine ⟨C,hC,?_⟩
  intro Q ν hQ hν hν' s r hs hr ht
  let A := fun i => dyadic (Q^r i)
  have hq : 1 ≤ Q := by linarith
  have hq0 : 0 < Q := by linarith
  have hr₁ (i) : 1 ≤ Q^r i := Real.one_le_rpow hq (hr i).1
  have hr₂ (i) : Q^r i ≤ Q := (Real.rpow_le_rpow_of_exponent_le hq
    (show r i ≤ 1 by linarith only [(hr i).2,hν'])).trans_eq (Real.rpow_one _)
  have hcard (i) : ((A i).card:ℝ) ≤ 2*Q^r i := (dyadic_card_bounds (hr₁ i)).2
  have htotal : ((Fintype.piFinset A).card:ℝ) ≤ ∏ i, (2*Q^r i) := by
    rw [Fintype.card_piFinset,Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hcard i)
  have h16 : (2:ℝ)^s ≤ 16 := by
    have := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) hs
    norm_num at this
    exact this
  apply hstep Q ν (∑ i, r i) hq hν hν' ht A
  · calc
      _ ≤ ∏ i, (2*Q^r i) := htotal
      _ ≤ ∏ _ : Fin s, (2*Q) := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => by gcongr; exact hr₂ i)
      _ = (2*Q)^s := by simp
      _ ≤ (2*Q)^4 := pow_le_pow_right₀ (by linarith) hs
      _ ≤ 8*(Q^2)^3 := by
        have hsq : 2 ≤ Q^2 := by nlinarith only [sq_nonneg (Q-1),hQ]
        nlinarith only [mul_nonneg (show 0≤Q^4 by positivity) (sub_nonneg.mpr hsq)]
  · apply htotal.trans
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←Real.rpow_sum_of_pos hq0]
    exact mul_le_mul_of_nonneg_right (by linarith only [h16] : (2:ℝ)^s ≤ 256) (by positivity)
  · intro z hz
    have h₁ (i) : (z i:ℝ) ≤ 2*Q^r i :=
      (show (z i:ℝ) ≤ ((⌊2*Q^r i⌋₊:ℕ):ℝ) by
        exact_mod_cast (mem_Ioc.mp (Fintype.mem_piFinset.mp hz i)).2).trans (Nat.floor_le (by positivity))
    have h₂ (i) : (z i:ℝ)^5 ≤ 32*Q^(4+ν) := by
      calc
        _ ≤ (2*Q^r i)^5 := by gcongr; exact h₁ i
        _ = 32*Q^(r i*5) := by
          rw [mul_pow,←Real.rpow_mul_natCast hq0.le];norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq (by linarith only [(hr i).2])) (by norm_num)
    push_cast
    calc
      _ ≤ ∑ _ : Fin s,32*Q^(4+ν) := sum_le_sum (fun i _ => h₂ i)
      _ = (s:ℝ)*32*Q^(4+ν) := by simp [mul_assoc]
      _ ≤ 256*Q^(4+ν) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsr : (s:ℝ) ≤ 4 := by exact_mod_cast hs
        linarith

def paperTail (P : ℝ) (j n : ℕ) (i : Fin n) := integerRanges P (min (j+i.val) 9)
def tailMean (P : ℝ) (j n : ℕ) := moment (box (paperTail P j n))

theorem tail_successor (P : ℝ) (j n : ℕ) :
    tailMean P j (n+1) = moment (fun x => fifth (integerRanges P (min j 9)) x*
      box (paperTail P (j+1) n) x) := by
  unfold tailMean
  congr 1
  funext x
  simp only [KawadaQuinticMoments.box,Fin.prod_univ_succ,paperTail,Fin.val_zero,Nat.add_zero,Fin.val_succ]
  simp only [Nat.add_succ,Nat.succ_add]

theorem terminal_scale {P : ℝ} (hP : 0 ≤ P) :
    rangeSize P 9=(rangeSize P 8)^(8/9:ℝ) := by
  unfold rangeSize
  rw [←Real.rpow_mul hP]
  exact congrArg (fun t : ℝ => P^t) (by norm_num [KawadaQuinticIntegral.rangeExponent])

theorem terminal_three (P : ℝ) : tailMean P 8 3 = moment (fun x =>
    fifth (integerRanges P 8) x*(fifth (integerRanges P 9) x)^2) := by
  unfold tailMean
  congr 1;funext x
  norm_num [KawadaQuinticMoments.box,paperTail,Fin.prod_univ_succ] <;> ring <;> simp

theorem first_ten (P : ℝ) : tailMean P 1 10=moment (full (integerRanges P 1) (integerRanges P)) := by
  unfold tailMean full
  congr 1

/-- Both deep steps of Lemma 6.1. An error in the terminal mean is inherited
multiplicatively, since the right side uses the actual inner integral. -/
theorem two_inner_recurrences {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j n : ℕ), (j=7 ∧ n=3) ∨ (j=6 ∧ n=4) →
      ∀ᶠ P : ℝ in atTop, tailMean P j (n+1) ≤
        C*(rangeSize P j)^(1+ε)*tailMean P (j+1) n := by
  obtain ⟨C,hC,hstep⟩ := diminishing_box_step hε
  refine ⟨C,hC,?_⟩
  intro j n hj
  let e := KawadaQuinticIntegral.rangeExponent j
  let r (i : Fin n) := KawadaQuinticIntegral.rangeExponent (min (j+1+i.val) 9)/e
  let ν := 5*r ⟨0,by rcases hj with h|h <;> omega⟩-4
  have he : 0 < e := by
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [e,KawadaQuinticIntegral.rangeExponent]
  have hn : n ≤ 4 := by rcases hj with h|h <;> omega
  have hj9 : min j 9=j := min_eq_left (by rcases hj with h|h <;> omega)
  have hv : 0 ≤ ν ∧ ν ≤ 1/4 := by
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [ν,r,e,KawadaQuinticIntegral.rangeExponent]
  have hr (i) : 0 ≤ r i ∧ 5*r i ≤ 4+ν := by
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> norm_num [ν,r,e,KawadaQuinticIntegral.rangeExponent]
  have ht : 7*ν+∑ i,r i ≤ 4 := by
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [ν,r,e,KawadaQuinticIntegral.rangeExponent,Fin.sum_univ_succ]
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop he).eventually_ge_atTop 2] with P hP hQ
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hh (i : Fin n) : (P^e)^r i=rangeSize P (min (j+1+i.val) 9) := by
    unfold rangeSize
    rw [←Real.rpow_mul hp.le]
    congr 1
    dsimp only [r];field_simp
  have eq : (fun i => dyadic ((P^e)^r i))=paperTail P (j+1) n := by
    funext i
    rw [hh];rfl
  have h := hstep _ ν hQ hv.1 hv.2 r hn hr ht
  dsimp only at h
  rw [eq] at h
  rw [tail_successor,hj9]
  exact h

/-- The two inner recurrences together introduce only an arbitrarily small P-power.
In particular any terminal loss P^δ survives with the same δ. -/
theorem inner_terminal_transfer {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop,
      tailMean P 6 5 ≤ C*(rangeSize P 6*rangeSize P 7)*P^ε*tailMean P 8 3 := by
  obtain ⟨C,hC,hstep⟩ := two_inner_recurrences (show 0 < ε/2 by positivity)
  refine ⟨C^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hstep 6 4 (by decide),hstep 7 3 (by decide)] with P hP h₆ h₇
  have hp : 0 < P := zero_lt_one.trans_le hP
  have bounds (j : ℕ) (hj : j=6 ∨ j=7) :
      (rangeSize P j)^(1+ε/2) ≤ rangeSize P j*P^(ε/2) := by
    have he : KawadaQuinticIntegral.rangeExponent j ≤ 1 := by
      rcases hj with rfl|rfl <;> norm_num [KawadaQuinticIntegral.rangeExponent]
    have hs : 0 < rangeSize P j := Real.rpow_pos_of_pos hp _
    rw [Real.rpow_add hs,Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ hs.le
    apply Real.rpow_le_rpow _ _ (by positivity)
    · exact hs.le
    · exact (Real.rpow_le_rpow_of_exponent_le hP he).trans_eq (Real.rpow_one _)
  have hm : 0 ≤ tailMean P 8 3 := by
    unfold tailMean moment
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    positivity
  calc
    _ ≤ C*(rangeSize P 6)^(1+ε/2)*tailMean P 7 4 := h₆
    _ ≤ C*(rangeSize P 6)^(1+ε/2)*(C*(rangeSize P 7)^(1+ε/2)*tailMean P 8 3) :=
      mul_le_mul_of_nonneg_left h₇ (by dsimp [rangeSize];positivity)
    _ ≤ C*(rangeSize P 6*P^(ε/2))*(C*(rangeSize P 7*P^(ε/2))*tailMean P 8 3) := by
      have hleft := mul_le_mul_of_nonneg_left (bounds 6 (Or.inl rfl)) hC.le
      have hright := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bounds 7 (Or.inr rfl)) hC.le) hm
      have hs₆ : 0≤rangeSize P 6 := Real.rpow_nonneg hp.le _
      have hs₇ : 0≤rangeSize P 7 := Real.rpow_nonneg hp.le _
      exact mul_le_mul hleft hright (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hs₇ _)) hm)
        (mul_nonneg hC.le (mul_nonneg hs₆ (Real.rpow_nonneg hp.le _)))
    _ = _ := by
      rw [show P^ε=P^(ε/2)*P^(ε/2) by rw [←Real.rpow_add hp];congr 1;ring]
      ring

end KawadaWooley.QuinticDavenport
end
end
