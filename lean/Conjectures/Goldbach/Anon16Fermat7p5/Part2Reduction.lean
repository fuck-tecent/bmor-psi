import Conjectures.Goldbach.Anon16Fermat7p5.Part1Arithmetic

/- Adapted from the local Anon16Fermat7p11 team draft, following Dahmen–Siksek §4. -/
noncomputable section
namespace Fermat75

private def integralForm (w : K) : Prop :=
  ∃ a b c : ℤ, w = (a : K) + (b : K)*t + (c : K)*t^2

private theorem integralForm_mul {w z : K} (hw : integralForm w) (hz : integralForm z) :
    integralForm (w*z) := by
  obtain ⟨a,b,c,rfl⟩ := hw
  obtain ⟨d,e,f,rfl⟩ := hz
  refine ⟨a*d + (b*f + c*e) - c*f, a*e+b*d+2*(b*f+c*e)-c*f,
    a*f+b*e+c*d-(b*f+c*e)+3*c*f, ?_⟩
  push_cast
  linear_combination ((b:K)*f+c*e+c*f*(t-1))*cubic

private theorem numerator_form (x y : ℤ) :
    Q t₂ x y + 2*(t+1)*((x:K)+y)^2 =
      (2-t)*((t^2+3*t+2)*((x:K)+y)^2 - (t+2)*x*y) := by
  unfold Q t₂
  linear_combination ((x:K)+y)^2*cubic

private theorem discC {x y : ℤ} {Y : K} (hs : ¬ (7 : ℤ) ∣ x+y)
    (hY : Y * Q t₂ x y = Q t₂ x y + 2*(t+1)*((x:K)+y)^2) : Disc Y := by
  have hn : integralForm ((t^2+3*t+2)*((x:K)+y)^2 - (t+2)*x*y) := by
    refine ⟨2*(x+y)^2-2*x*y, 3*(x+y)^2-x*y, (x+y)^2, ?_⟩
    push_cast
    ring
  have h1 : integralForm (Q t x y) := by
    refine ⟨x^2+y^2, x*y, 0, ?_⟩
    unfold Q
    push_cast
    ring
  have h3 : integralForm (Q t₃ x y) := by
    refine ⟨x^2+x*y+y^2, -(x*y), -(x*y), ?_⟩
    unfold Q t₃
    push_cast
    ring
  obtain ⟨u,v,r,he⟩ := integralForm_mul hn (integralForm_mul h1 h3)
  refine ⟨H x y, sevenH hs, u, v, r, ?_⟩
  rw [← prodQ, ← he, ← mul_assoc (2-t), ← numerator_form, ← hY]
  ring

private theorem not_signC {x y : ℤ} {Y : K} (hxy : x*y ≠ 0)
    (hY : Y * Q t₂ x y = Q t₂ x y + 2*(t+1)*((x:K)+y)^2) :
    Y ≠ 2*t+3 ∧ Y ≠ -(2*t+3) := by
  unfold Q t₂ at hY
  constructor
  · intro he
    rw [he] at hY
    have hz : ((-3*x*y : ℤ) : K) + ((-2*x*y : ℤ) : K)*t + ((0 : ℤ) : K)*t^2 = 0 := by
      push_cast
      linear_combination hY/2 - (x:K)*y*cubic
    have h := (linInd _ _ _ hz).1
    rw [mul_assoc] at h
    exact (mul_ne_zero (by decide : (-3 : ℤ) ≠ 0) hxy) h
  · intro he
    rw [he] at hY
    have hz : ((3*(x+y)^2-7*x*y : ℤ) : K) + ((2*(x+y)^2-2*x*y : ℤ) : K)*t +
        ((x*y : ℤ) : K)*t^2 = 0 := by
      push_cast
      linear_combination -hY/2 - (x:K)*y*cubic
    exact hxy (linInd _ _ _ hz).2.2

theorem toC {x y a : ℤ} {g h : K} (hxy : x*y ≠ 0) (hs : ¬ (7 : ℤ) ∣ x+y)
    (ha : x+y=a^5) (hg : Q t x y = g^5) (hh : Q t₂ x y = h^5) :
    ∃ X Y : K, OnC X Y ∧ Disc Y ∧ Y ≠ 0 ∧ Y ≠ 2*t+3 ∧ Y ≠ -(2*t+3) := by
  have hH : H x y ≠ 0 := fun h0 => sevenH hs (h0 ▸ dvd_zero _)
  have hq : Q t₂ x y ≠ 0 := by
    intro h0
    have he := prodQ x y
    rw [h0, mul_zero, zero_mul] at he
    exact hH (by exact_mod_cast he.symm)
  let X := (a:K)^2 * g / h^2
  let Y := 1 + 2*(t+1)*((x:K)+y)^2 / Q t₂ x y
  have hY : Y * Q t₂ x y = Q t₂ x y + 2*(t+1)*((x:K)+y)^2 := by
    dsimp only [Y]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hq]
  have hn : Y ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hY
    have hz : ((3*(x^2+y^2)+2*x*y : ℤ) : K) + ((2*(x+y)^2 : ℤ) : K)*t +
        ((x*y : ℤ) : K)*t^2 = 0 := by
      push_cast
      unfold Q t₂ at hY
      linear_combination -hY
    exact hxy (linInd _ _ _ hz).2.2
  refine ⟨X, Y, ?_, discC hs hY, hn, not_signC hxy hY⟩
  have ha' : (x:K)+y = (a:K)^5 := by exact_mod_cast ha
  have hX : X^5 * (Q t₂ x y)^2 = ((x:K)+y)^2 * Q t x y := by
    dsimp only [X]
    rw [div_pow, mul_pow, pow_right_comm (h:K) 2 5, ← hh,
      div_mul_cancel₀ _ (pow_ne_zero _ hq), pow_right_comm (a:K) 2 5, ← ha', ← hg]
  unfold OnC
  apply mul_right_cancel₀ (pow_ne_zero 2 hq)
  rw [← mul_pow Y, hY, add_mul, mul_assoc (4 * _), hX]
  unfold Q t₂
  ring

end Fermat75
end

noncomputable section
namespace Fermat75

def Jet (Y : K) : Prop :=
  ∃ a b u v w : ℤ, ¬ (7:ℤ) ∣ a+2*b ∧ ¬ (7:ℤ) ∣ v+4*w+10*b ∧
    (7:ℤ) ∣ u+2*v+4*w-2*(a+2*b) ∧ Y*((a:K)+t₃*b) = (u:K)+v*t+w*t^2

private theorem unitD4 :
    ((t^2*t₂)^2)^5 * (U t₃ 1 3)^2 =
      (2*t^2+3*t+1) * U t 1 3 * U t₂ 1 3 := by
  have hn : t*t₂*t₃ = 1 := by
    unfold t₂ t₃
    linear_combination (1-t^2)*cubic
  have ht : 2+t = t₃^2 := by
    unfold t₃
    linear_combination (-t-1)*cubic
  have hr : 2+t₂ = t^2 := by unfold t₂; ring
  have hw : 2+t₃ = t₂^2 := by
    unfold t₂ t₃
    linear_combination (1-t)*cubic
  have hv : 2*t^2+3*t+1 = (t^2*t₃)^2 := by
    unfold t₃
    linear_combination (-t^5-t^4-t^2-t-1)*cubic
  unfold U
  rw [ht, hr, hw, hv]
  calc
    _ = (t*t₂*t₃)^8 * ((t^2*t₃)^2 * ((t₃^2)^1*(t^2)^3) * ((t^2)^1*(t₂^2)^3)) := by ring
    _ = _ := by rw [hn, one_pow, one_mul]

private theorem jet_nonzero {x y : ℤ} (hs : ¬ (7:ℤ) ∣ x+y) :
    ¬ (7:ℤ) ∣ 10*(x^2+y^2)+5*(x*y) := by
  have h : ∀ a b : ZMod 7, a+b ≠ 0 → 10*(a^2+b^2)+5*(a*b) ≠ 0 := by decide
  have hx : ((x+y:ℤ) : ZMod 7) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs
  push_cast at hx
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
  push_cast at hz
  exact h x y hx hz

def numD4 (a b : K) : K := (2*t^2+2*t-3)*a+(-t^2-t+3)*b

private theorem jetD4 {x y : ℤ} {Y : K} (hs : ¬ (7:ℤ) ∣ x+y)
    (hY : Y * Q t₃ x y = numD4 ((x:K)^2+(y:K)^2) ((x:K)*y)) : Jet Y := by
  let a := x^2+y^2
  let b := x*y
  refine ⟨a, b, -3*a+3*b, 2*a-b, 2*a-b, ?_, ?_, ?_, ?_⟩
  · rw [show a+2*b = (x+y)^2 by dsimp only [a,b]; ring]
    exact fun h => hs (prime_seven.dvd_of_dvd_pow h)
  · rw [show 2*a-b+4*(2*a-b)+10*b = 10*a+5*b by ring]
    exact jet_nonzero hs
  · exact ⟨a-b, by ring⟩
  · dsimp only [a,b]
    push_cast
    unfold Q numD4 at hY
    linear_combination hY

set_option maxHeartbeats 800000 in
theorem identityD4 (a b : K) :
    (numD4 a b)^2 = (a+t₃*b)^2 -
      4*(20*t^2+11*t-45)*(2*t^2+3*t+1)*(a+t*b)*(a+t₂*b) := by
  unfold numD4 t₂ t₃
  linear_combination (172*a^2 - 340*a*b + 160*b^2*t^4 - 8*b^2 +
    t^3*(160*a*b+168*b^2) + t^2*(328*a*b-316*b^2) +
    t*(164*a^2-152*a*b-340*b^2))*cubic

theorem toD4 {x y : ℤ} {g h k : K} (hs : ¬ (7 : ℤ) ∣ x+y)
    (h1 : Q t x y = U t 1 3 * g^5) (h2 : Q t₂ x y = U t₂ 1 3 * h^5)
    (h3 : Q t₃ x y = U t₃ 1 3 * k^5) : ∃ X Y : K, OnD4 X Y ∧ Jet Y := by
  have hq : Q t₃ x y ≠ 0 := by
    intro he
    have hp := prodQ x y
    rw [he, mul_zero] at hp
    have h0 : H x y = 0 := by exact_mod_cast hp.symm
    exact sevenH hs (h0 ▸ dvd_zero _)
  have hk : k ≠ 0 := by
    intro h0
    apply hq
    rw [h3, h0, zero_pow (by decide : 5 ≠ 0), mul_zero]
  let X := ((t^2*t₂)^2)*g*h/k^2
  let Y := numD4 ((x:K)^2+(y:K)^2) ((x:K)*y) / Q t₃ x y
  have hY : Y * Q t₃ x y = numD4 ((x:K)^2+(y:K)^2) ((x:K)*y) :=
    div_mul_cancel₀ _ hq
  have hX : X^5 * (Q t₃ x y)^2 = (2*t^2+3*t+1)*Q t x y*Q t₂ x y := by
    dsimp only [X]
    rw [h1, h2, h3, mul_pow (U t₃ 1 3), mul_comm ((U t₃ 1 3)^2), ← mul_assoc,
      div_pow, pow_right_comm k 2 5, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hk)),
      mul_pow, mul_pow]
    linear_combination g^5*h^5*unitD4
  refine ⟨X, Y, ?_, jetD4 hs hY⟩
  unfold OnD4
  apply mul_right_cancel₀ (pow_ne_zero 2 hq)
  rw [← mul_pow Y, hY, sub_mul, one_mul, mul_assoc (4 * _), hX, identityD4]
  unfold Q
  ring

end Fermat75
end

/- Adapted from the local Anon16Fermat7p11 team draft, following Dahmen–Siksek §4. -/
noncomputable section
namespace Fermat75
open Polynomial

/-- Affine ideal presentation of the Jacobian with the single point at infinity removed.
Only nonzero ideals participate. -/
abbrev Coord (p : K[X]) := QuadraticAlgebra K[X] p 0
abbrev Divisors (p : K[X]) := FreeAbelianGroup (Ideal (Coord p))

def relations (p : K[X]) : AddSubgroup (Divisors p) :=
  AddSubgroup.closure {D |
    (∃ I J : Ideal (Coord p), I ≠ ⊥ ∧ J ≠ ⊥ ∧
      D = FreeAbelianGroup.of (I*J) - FreeAbelianGroup.of I - FreeAbelianGroup.of J) ∨
    (∃ a : Coord p, D = FreeAbelianGroup.of (Ideal.span {a}))}

abbrev Jac (p : K[X]) := Divisors p ⧸ relations p

def abel (p : K[X]) (u v : K) : Jac p :=
  QuotientAddGroup.mk (FreeAbelianGroup.of
    (Ideal.span {⟨X-C u,0⟩,⟨-C v,1⟩} : Ideal (Coord p)))

def c3 : K[X] := 1 + C (4*(t^2+3*t+2))*X^5
def d2 : K[X] := 1 - C (4*((-t^2+4*t+3)/7^3))*X^5
def d4 : K[X] := 1 - C (4*(20*t^2+11*t-45))*X^5

theorem eval_c3 (x y : K) : OnC x y ↔ y^2 = c3.eval x := by simp [c3, OnC]
theorem eval_d2 (x y : K) : OnD2 x y ↔ y^2 = d2.eval x := by simp [d2, OnD2]
theorem eval_d4 (x y : K) : OnD4 x y ↔ y^2 = d4.eval x := by simp [d4, OnD4]

def Dependent {p : K[X]} (A B : Jac p) : Prop :=
  ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • A + b • B = 0

def Torsion {p : K[X]} (A : Jac p) : Prop := ∃ n : ℕ, 0 < n ∧ n • A = 0

theorem knownC : OnC 1 (2*t+3) := by unfold OnC; ring

theorem knownD4 : OnD4 1 (-(6*t^2+4*t-13)) := by
  unfold OnD4
  linear_combination (36*t+12)*cubic

end Fermat75
end

namespace Fermat75

def Small (G : Type) [AddCommGroup G] : Prop :=
  ∃ R : G, ∀ P : G, ∃ Q : G, P = (2:ℕ) • Q ∨ P = R + (2:ℕ) • Q

def TrivialModTwo (G : Type) [AddCommGroup G] : Prop :=
  ∀ P : G, ∃ Q : G, P = (2:ℕ) • Q

variable {G : Type} [AddCommGroup G]

private theorem freeProjection (hf : Module.Finite ℤ G) :
    ∃ (n : ℕ) (f : G →+ (Fin n →₀ ℤ)), Function.Surjective f ∧
      ∀ P : G, f P = 0 → ∃ m : ℕ, 0 < m ∧ m • P = 0 := by
  classical
  have : AddGroup.FG G := Module.Finite.iff_addGroup_fg.mp hf
  obtain ⟨n, ι, fi, p, hp, e, ⟨F⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let T := DirectSum ι (fun i => ZMod (p i ^ e i))
  have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite T := by
    unfold T
    exact Finite.of_injective (fun v => fun i => v i) (fun a b h => by ext i; exact congrFun h i)
  refine ⟨n, (AddMonoidHom.fst _ T).comp F.toAddMonoidHom, ?_, ?_⟩
  · intro v
    exact ⟨F.symm (v,0), by simp⟩
  intro P hP
  change (F P).1 = 0 at hP
  refine ⟨Nat.card T, Nat.card_pos, F.injective ?_⟩
  rw [map_nsmul, map_zero]
  apply Prod.ext
  · simp [hP]
  · exact card_nsmul_eq_zero' (G := T) (x := (F P).2)

theorem trivial_torsion (hf : Module.Finite ℤ G) (h : TrivialModTwo G) (P : G) :
    ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  obtain ⟨n,f,hs,ht⟩ := freeProjection hf
  apply ht P
  ext i
  obtain ⟨U,hu⟩ := hs (Finsupp.single i 1)
  obtain ⟨V,hv⟩ := h U
  rw [hv, map_nsmul] at hu
  have he := DFunLike.congr_fun hu i
  simp [two_smul] at he
  omega

theorem small_relation (hf : Module.Finite ℤ G) (h : Small G) (P Q : G) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • P + b • Q = 0 := by
  obtain ⟨n,f,hs,ht⟩ := freeProjection hf
  obtain ⟨R,hR⟩ := h
  have uniq (i j : Fin n) : i = j := by
    by_contra hij
    have odd (k : Fin n) : ∃ V : G, f R + (2:ℕ) • f V = Finsupp.single k 1 := by
      obtain ⟨U,hu⟩ := hs (Finsupp.single k 1)
      obtain ⟨V,hv|hv⟩ := hR U
      · rw [hv, map_nsmul] at hu
        have he := DFunLike.congr_fun hu k
        simp [two_smul] at he
        omega
      · rw [hv, map_add, map_nsmul] at hu
        exact ⟨V,hu⟩
    obtain ⟨A,ha⟩ := odd i
    obtain ⟨B,hb⟩ := odd j
    have h1 := DFunLike.congr_fun ha i
    have h2 := DFunLike.congr_fun hb i
    simp [two_smul, Finsupp.single_eq_of_ne hij] at h1 h2
    omega
  by_cases hP : f P = 0
  · obtain ⟨m,hm,he⟩ := ht P hP
    exact ⟨m,0,Or.inl (by omega),by simpa using he⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin n, f P i ≠ 0 := by
    by_contra! hh
    exact hP (by ext i; exact hh i)
  have hk : f ((f Q i) • P + (-(f P i)) • Q) = 0 := by
    rw [map_add, map_zsmul, map_zsmul]
    ext j
    rw [uniq j i]
    simp [zsmul_eq_mul, mul_comm]
  obtain ⟨m,hm,he⟩ := ht _ hk
  refine ⟨(m:ℤ)*f Q i,(m:ℤ)*(-f P i),Or.inr (mul_ne_zero (by omega) (neg_ne_zero.mpr hi)),?_⟩
  rw [mul_smul, mul_smul, ← smul_add, natCast_zsmul]
  exact he

end Fermat75
