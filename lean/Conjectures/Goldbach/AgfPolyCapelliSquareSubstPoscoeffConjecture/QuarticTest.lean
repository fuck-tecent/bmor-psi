import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Reflection

/-! An integer test for quartics. For two quadratic factors, t is the
sum of the two products of opposite endpoint coefficients. The equations
for the three inner coefficients then give a cubic constraint on t and
three square constraints. A linear factor gives an integer equation in
its two coefficients. -/

namespace CapelliSplit.Four
open Polynomial PosSplit Finset

def NoLinear (A B C D E : ℤ) : Prop :=
  ∀ c a : ℤ, |c| ≤ A → |a| ≤ E → a ≠ 0 →
    A*a^4 - B*c*a^3 + C*c^2*a^2 - D*c^3*a + E*c^4 ≠ 0

def NoPair (A B C D E : ℤ) : Prop :=
  ∀ t : ℤ, |t| ≤ A*E+1 →
    (∃ x : ℤ, x*x = t*t-4*A*E) →
    (∃ x : ℤ, x*x = B*B-4*A*(C-t)) →
    (∃ x : ℤ, x*x = D*D-4*E*(C-t)) →
    (t*t-4*A*E)*(C-t) ≠ t*B*D-A*D*D-E*B*B

private theorem crossBound {u v : ℤ} (h : 0 < u*v) :
    |u+v| ≤ u*v+1 := by
  have hx : 1 ≤ |u| := by have := abs_pos.mpr (left_ne_zero_of_mul h.ne'); omega
  have hy : 1 ≤ |v| := by have := abs_pos.mpr (right_ne_zero_of_mul h.ne'); omega
  refine (abs_add_le u v).trans ?_
  have he : |u| * |v| = u*v := by rw [← abs_mul,abs_of_pos h]
  nlinarith [mul_nonneg (show 0 ≤ |u|-1 by omega) (show 0 ≤ |v|-1 by omega)]

private theorem excludePair {a b c d x y : ℤ} (ha : 0 < c*d) (he : 0 < a*b)
    (h : NoPair (c*d) (c*y+x*d) (c*b+x*y+a*d) (x*b+a*y) (a*b)) : False := by
  let t := c*b+a*d
  have hu : |t| ≤ c*d*(a*b)+1 := by
    rw [show c*d*(a*b) = c*b*(a*d) by ring]
    exact crossBound (by rw [show c*b*(a*d) = c*d*(a*b) by ring]; exact mul_pos ha he)
  exact h t hu ⟨c*b-a*d,by unfold t; ring⟩ ⟨c*y-x*d,by unfold t; ring⟩
    ⟨x*b-a*y,by unfold t; ring⟩ (by unfold t; ring)

private theorem excludeLinear {a b c d x y : ℤ} (ha : 0 < c*d) (he : 0 < a*b)
    (h : NoLinear (c*d) (c*x+a*d) (c*y+a*x) (c*b+a*y) (a*b)) : False := by
  refine h c a (Int.le_of_dvd ha ((abs_dvd _ _).2 (dvd_mul_right _ _)))
    (Int.le_of_dvd he ((abs_dvd _ _).2 (dvd_mul_right _ _)))
      (left_ne_zero_of_mul he.ne') ?_
  ring

variable {f g h : ℤ[X]}

private theorem smaller {f g h : ℤ[X]} (hf : f.natDegree = 4)
    (ha : 0 < f.coeff 0) (he : 0 < f.coeff 4) (hg : 0 < g.natDegree)
    (hh : g.natDegree ≤ h.natDegree) (hm : f = g*h)
    (hn : NoLinear (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4))
    (hp : NoPair (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4)) : False := by
  have nz : f ≠ 0 := fun e => by simp [e] at hf
  have hx := mul_ne_zero_iff.mp (hm ▸ nz : g*h ≠ 0)
  have hsum : g.natDegree + h.natDegree = 4 := by rw [← natDegree_mul hx.1 hx.2,← hm,hf]
  have htop : f.coeff 4 = g.coeff g.natDegree * h.coeff h.natDegree := by
    rw [← hf]
    change f.leadingCoeff = g.leadingCoeff * h.leadingCoeff
    rw [hm,leadingCoeff_mul]
  have h0 : f.coeff 0 = g.coeff 0 * h.coeff 0 := by rw [hm,mul_coeff_zero]
  rw [htop] at he
  rw [h0] at ha
  have h1 : f.coeff 1 = g.coeff 0 * h.coeff 1 + g.coeff 1 * h.coeff 0 := by
    rw [hm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ]
  have h2 : f.coeff 2 = g.coeff 0 * h.coeff 2 + g.coeff 1 * h.coeff 1 +
      g.coeff 2 * h.coeff 0 := by
    rw [hm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ]
  have h3 : f.coeff 3 = g.coeff 0 * h.coeff 3 + g.coeff 1 * h.coeff 2 +
      g.coeff 2 * h.coeff 1 + g.coeff 3 * h.coeff 0 := by
    rw [hm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ]
  have g3 : g.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with heq|heq
  · have h' : h.natDegree = 3 := by omega
    have g2 : g.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [heq,h'] at he htop
    simp only [h0,h1,h2,h3,htop,g2,g3,zero_mul,add_zero] at hn
    exact excludeLinear ha he hn
  · have h' : h.natDegree = 2 := by omega
    have h3' : h.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [heq,h'] at he htop
    rw [h0,h1,h2,h3,htop,h3',g3,mul_zero,zero_mul,zero_add,add_zero] at hp
    exact excludePair ha he hp

theorem irreducibleFour (hf : f.natDegree = 4) (prim : f.IsPrimitive)
    (ha : 0 < f.coeff 0) (he : 0 < f.coeff 4)
    (hn : NoLinear (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4))
    (hp : NoPair (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4)) :
    Irreducible f := by
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega,?_⟩
  intro g h hmul
  have unit (p : ℤ[X]) (hd : p.natDegree = 0) (hdv : p ∣ f) : IsUnit p := by
    rw [eq_C_of_natDegree_eq_zero hd] at hdv ⊢
    exact isUnit_C.mpr (prim _ hdv)
  by_cases hg : g.natDegree = 0
  · exact Or.inl (unit g hg ⟨h,hmul⟩)
  by_cases hh : h.natDegree = 0
  · exact Or.inr (unit h hh ⟨g,by rw [mul_comm]; exact hmul⟩)
  exfalso
  rcases le_total g.natDegree h.natDegree with e|e
  · exact smaller hf ha he (Nat.pos_of_ne_zero hg) e hmul hn hp
  · exact smaller hf ha he (Nat.pos_of_ne_zero hh) e (hmul.trans (mul_comm _ _)) hn hp

def scan (b : ℤ) (P : ℤ → Bool) : Bool :=
  (List.range (2*b.toNat+1)).all fun i => P ((i : ℤ) - b)

private theorem scan_sound {b t : ℤ} {P : ℤ → Bool} (h : scan b P = true)
    (ht : |t| ≤ b) : P t = true := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hi : (t+b).toNat < 2*b.toNat+1 := by omega
  have := List.all_eq_true.mp h (t+b).toNat (List.mem_range.mpr hi)
  rwa [show ((t+b).toNat : ℤ) - b = t by omega] at this

def square (m : ℤ) : Bool := Int.sqrt m * Int.sqrt m == m

private theorem squareOk {m : ℤ} (h : ∃ x : ℤ, x*x = m) : square m = true :=
  beq_iff_eq.mpr ((Int.exists_mul_self _).mp h)

def test (A B C D E : ℤ) : Bool :=
  (0 < A) && (0 < E) &&
  (A == 1 || B == 1 || C == 1 || D == 1 || E == 1 || A-E == 1) &&
  scan A (fun c => scan E (fun a => a == 0 ||
    A*a^4 - B*c*a^3 + C*c^2*a^2 - D*c^3*a + E*c^4 != 0)) &&
  scan (A*E+1) (fun t =>
    !(square (t*t-4*A*E) && square (B*B-4*A*(C-t)) && square (D*D-4*E*(C-t))) ||
    (t*t-4*A*E)*(C-t) != t*B*D-A*D*D-E*B*B)

theorem testSound (hf : f.natDegree = 4)
    (ht : test (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4) = true) :
    Irreducible f := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨ha,he⟩,hp⟩,hl⟩,hq⟩ := ht
  refine irreducibleFour hf ?_ ha he ?_ ?_
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    apply isUnit_of_dvd_one
    have hv := (C_dvd_iff_dvd_coeff _ _).mp hr
    simp only [Bool.or_eq_true,beq_iff_eq] at hp
    rcases hp with (((((h|h)|h)|h)|h)|h) <;> rw [← h]
    · exact hv 0
    · exact hv 1
    · exact hv 2
    · exact hv 3
    · exact hv 4
    · exact dvd_sub (hv 0) (hv 4)
  · intro c a hc hb hz
    have hu := scan_sound (scan_sound hl hc) hb
    simpa [hz] using hu
  · intro t ht hx hy hz
    have hu := scan_sound hq ht
    simpa [squareOk hx,squareOk hy,squareOk hz] using hu

end CapelliSplit.Four
