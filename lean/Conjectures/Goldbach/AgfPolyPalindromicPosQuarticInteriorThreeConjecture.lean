import Mathlib
open Polynomial
namespace PalSolve

noncomputable def P (a b c : ℤ) : Polynomial ℤ :=
  C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C b * X + C a

def D (a b c : ℤ) := b^2 + 8*a^2 - 4*a*c
def Sq (n : ℤ) := ∃ x : ℤ, 0 ≤ x ∧ n = x^2
theorem square (x : ℤ) : Sq (x^2) := ⟨|x|, abs_nonneg _, (sq_abs x).symm⟩

theorem lin (a b c u v w x y z : ℤ)
    (e0 : u*w = a) (e1 : u*x+v*w = b) (e2 : u*y+v*x = c)
    (e3 : u*z+v*y = b) (e4 : v*z = a) :
    Sq (D a b c) := by
  suffices D a b c = (b - 2*(u*z+v*w))^2 by rw [this]; apply square
  unfold D
  linear_combination 4*(v*x-2*v*z)*e0 - 4*(u*z)*e3 - 4*(v*w)*e1 +
    4*a*e2 + 4*(u*y-2*a)*e4

theorem quad (a b c u v w x y z : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (small : a = 1 ∨ b = 1 ∨ c ≤ 2*a)
    (e0 : u*x = a) (e1 : u*y+v*x = b) (e2 : u*z+v*y+w*x = c)
    (e3 : v*z+w*y = b) (e4 : w*z = a) :
    Sq (D a b c) := by
  by_cases h : u = w
  · subst w
    have hx : x = z := mul_left_cancel₀ (show u ≠ 0 by intro hu; rw [hu,zero_mul] at e0; omega) (e0.trans e4.symm)
    subst z
    rw [← e0, ← e1, ← e2]
    unfold D
    convert square (u*y-v*x) using 1
    ring
  have l : v*x = w*y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination w*e3 - w*e1 + v*e0 - v*e4
  have r : u*y = v*z := by omega
  let t := u*z+w*x
  let s := v*y
  have ts : t+s = c := by unfold t s; omega
  have prod : (u*z)*(w*x) = a^2 := by
    linear_combination w*z*e0 + a*e4
  have hd : (2*a)^2 ≤ t^2 := by
    unfold t
    nlinarith only [prod, sq_nonneg (u*z-w*x)]
  have bs : s*(t+2*a) = b^2 := by
    unfold s t
    rw [← e1]
    linear_combination - (u*y)*r + - (v*x)*l - 2*v*y*e0
  have ht : 2*a ≤ t := by
    by_contra! hn
    have hh : t ≤ -(2*a) := by nlinarith
    have hs : 0 < s := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le (show t+2*a ≤ 0 by omega)]
  have hs : 1 ≤ s := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show s ≤ 0 by omega) (show 0 ≤ t+2*a by omega)]
  rcases small with h1|h1|h1
  · have ht' : t = 2 := by
      rw [h1] at prod
      norm_num at prod
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp prod with H|H <;> unfold t at * <;> omega
    unfold D
    convert square 0 using 1
    subst a
    nlinarith
  · nlinarith
  · omega

theorem criterion (a b c : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (prim : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d)
    (small : a = 1 ∨ b = 1 ∨ c ≤ 2*a) (ns : ¬ Sq (D a b c)) :
    Irreducible (P a b c) := by
  have e0 : (P a b c).coeff 0 = a := by simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have e1 : (P a b c).coeff 1 = b := by simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have e2 : (P a b c).coeff 2 = c := by simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have e3 : (P a b c).coeff 3 = b := by simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have e4 : (P a b c).coeff 4 = a := by simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have dg : (P a b c).natDegree = 4 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [e4]; omega)
    unfold P
    compute_degree
  have nz : P a b c ≠ 0 := by intro h; rw [h,natDegree_zero] at dg; omega
  have factor (p q : Polynomial ℤ) (he : P a b c = p*q)
      (le : p.natDegree ≤ q.natDegree) : IsUnit p := by
    have sum : p.natDegree + q.natDegree = 4 := by
      have hn : p*q ≠ 0 := he ▸ nz
      rw [← natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), ← he, dg]
    rw [he] at e0 e1 e2 e3 e4
    by_cases hp : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hp] at e0 e1 e2 ⊢
      rw [coeff_C_mul] at e0 e1 e2
      exact (prim _ (dvd_of_mul_right_eq _ e0) (dvd_of_mul_right_eq _ e1)
        (dvd_of_mul_right_eq _ e2)).map C
    have p3 := coeff_eq_zero_of_natDegree_lt (p := p) (n := 3) (by omega)
    have p4 := coeff_eq_zero_of_natDegree_lt (p := p) (n := 4) (by omega)
    have q4 := coeff_eq_zero_of_natDegree_lt (p := q) (n := 4) (by omega)
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      p3,p4,q4] at e0 e1 e2 e3 e4
    exfalso
    apply ns
    by_cases hp1 : p.natDegree = 1
    · have p2 := coeff_eq_zero_of_natDegree_lt (p := p) (n := 2) (by omega)
      simp [p2] at e2 e3 e4
      exact lin _ _ _ _ _ _ _ _ _ e0 e1 e2 e3 e4
    · have q3 := coeff_eq_zero_of_natDegree_lt (p := q) (n := 3) (by omega)
      simp [q3] at e3 e4
      rw [← add_assoc] at e2
      exact quad _ _ _ _ _ _ _ _ _ ha hb hc small e0 e1 e2 e3 e4
  refine ⟨fun h => by have := natDegree_eq_zero_of_isUnit h; omega, ?_⟩
  intro p q he
  rcases le_total p.natDegree q.natDegree with h|h
  · exact Or.inl (factor p q he h)
  · exact Or.inr (factor q p (he.trans (mul_comm _ _)) h)

theorem mon (b c : ℤ) (hb : 1 ≤ b) (hc : 1 ≤ c) (ns : ¬ Sq (D 1 b c)) :
    Irreducible (P 1 b c) :=
  criterion _ _ _ le_rfl hb hc (fun _ h _ _ => isUnit_of_dvd_one h) (.inl rfl) ns

theorem mid (a c : ℤ) (ha : 1 ≤ a) (hc : 1 ≤ c) (ns : ¬ Sq (D a 1 c)) :
    Irreducible (P a 1 c) :=
  criterion _ _ _ ha le_rfl hc (fun _ _ h _ => isUnit_of_dvd_one h) (.inr (.inl rfl)) ns

theorem between {n x : ℤ} (hx : 0 ≤ x) (lo : x^2 < n) (hi : n < (x+1)^2) : ¬ Sq n := by
  rintro ⟨y,hy,rfl⟩
  rcases le_or_gt y x with h|h
  · nlinarith
  · have : x+1 ≤ y := by omega
    nlinarith

theorem gap {x y k : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 < k)
    (e : y^2 = x^2 + 2*k) : x+2 ≤ y := by
  have h : x < y := by nlinarith
  by_contra! hn
  have : y = x+1 := by omega
  subst y
  ring_nf at e
  omega

theorem monOne (b : ℤ) (hb : 1 ≤ b) : ¬ Sq (D 1 b 1) := by
  rintro ⟨y,hy,e⟩
  unfold D at e
  have hh := gap (x := b) (y := y) (k := 2) (by omega) hy (by decide) (by linarith)
  nlinarith

theorem plusFour (n : ℤ) (h : Sq n) (h' : Sq (n+4)) : n = 0 := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,e⟩ := h'
  have hh := gap (x := x) (y := y) (k := 2) hx hy (by decide) (by linarith)
  have : x = 0 := by nlinarith
  rw [this]; norm_num

theorem plusEight (n : ℤ) (h : Sq n) (h' : Sq (n+8)) : n = 1 := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,e⟩ := h'
  have hh := gap (x := x) (y := y) (k := 4) hx hy (by decide) (by linarith)
  have : x ≤ 1 := by nlinarith
  interval_cases x
  · exact (between (x := 2) (n := 8) (by decide) (by decide) (by decide)
      ⟨y,hy,by linarith⟩).elim
  · norm_num

theorem sep (a i j : ℤ) (ha : 3 ≤ a) (_hi : 1 ≤ i) (hj : j ≤ a)
    (hij : i < j) (hd : j ≤ i+2) (s : Sq (D a 1 i)) (t : Sq (D a 1 j)) : False := by
  obtain ⟨x,hx,ex⟩ := t
  obtain ⟨y,hy,ey⟩ := s
  unfold D at ex ey
  have e : y^2 = x^2 + 2*(2*a*(j-i)) := by linarith
  have hg := gap hx hy (show 0 < 2*a*(j-i) by nlinarith [mul_pos (show 0 < a by omega) (show 0 < j-i by omega)]) e
  have h : 2*a ≤ x := by nlinarith [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a-j by omega)]
  nlinarith [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ i+2-j by omega)]

theorem sep14 (a : ℤ) (ha : 4 ≤ a) (s : Sq (D a 1 1)) (t : Sq (D a 1 4)) : False := by
  obtain ⟨x,hx,ex⟩ := t
  obtain ⟨y,hy,ey⟩ := s
  unfold D at ex ey
  have hg := gap (x := x) (y := y) (k := 6*a) hx hy (by omega) (by linarith)
  have h : 2*a ≤ x := by nlinarith
  have hi : y < x+4 := by nlinarith
  have hl : y < 3*a := by nlinarith
  have : y = x+2 ∨ y = x+3 := by omega
  rcases this with rfl|rfl
  · linarith
  · ring_nf at ey ex
    omega

def Sol (A B C : ℤ) := ∃ a b c d e f : ℤ,
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ e ∧ 1 ≤ f ∧
    Irreducible (P a b c) ∧ Irreducible (P d e f) ∧
    a+d = A ∧ b+e = B ∧ c+f = C

theorem block (a b C : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : ¬ Sol (a+1) (b+1) C)
    (i : ℤ) (hi : 1 ≤ i) (hi' : i < C) (ns : ¬ Sq (D a 1 i)) : Sq (D 1 b (C-i)) := by
  by_contra he
  exact h ⟨a,1,i,1,b,C-i,by omega,le_rfl,hi,le_rfl,by omega,by omega,
    mid a i (by omega) hi ns,mon b _ (by omega) (by omega) he,rfl,by omega,by omega⟩

theorem diff3 (n : ℤ) (hn : 1 < n) (h : Sq n) : ¬ Sq (n+3) := by
  obtain ⟨x,hx,rfl⟩ := h
  have : 2 ≤ x := by nlinarith
  apply between hx <;> linarith

theorem fourSq (n : ℤ) (h : Sq n) (h' : Sq (n+4)) (h'' : Sq (n+8)) : False := by
  have := plusFour n h h'
  have := plusEight n h h''
  omega

end PalSolve

namespace PalSolve

theorem fourTest (n : ℤ)
    (h1 : Sq (n+4)) (h2 : Sq (n+8)) (h3 : Sq (n+12)) : False := by
  apply fourSq (n+4) h1
  · convert h2 using 1; ring
  · convert h3 using 1; ring

theorem first4 (n : ℤ) (h1 : Sq n) (h2 : Sq (n+4)) (h3 : Sq (n+12)) : False := by
  have hn := plusFour n h1 h2
  subst n
  exact between (x := 3) (by decide) (by decide) (by decide) h3

theorem last4 (n : ℤ) (h1 : Sq n) (h2 : Sq (n+8)) (h3 : Sq (n+12)) : False := by
  have hn := plusEight n h1 h2
  subst n
  exact between (x := 3) (by decide) (by decide) (by decide) h3

theorem large (a b C : ℤ) (ha : 4 ≤ a) (hb : 2 ≤ b) (hc : 5 ≤ C) :
    Sol (a+1) (b+1) C := by
  by_contra h
  have g := block a b C (by omega) hb h
  let n := D 1 b (C-1)
  have h1 : ¬ Sq (D a 1 1) → Sq n := g 1 (by decide) (by omega)
  have h2 : ¬ Sq (D a 1 2) → Sq (n+4) := by
    intro s
    convert g 2 (by decide) (by omega) s using 1
    unfold n D; ring
  have h3 : ¬ Sq (D a 1 3) → Sq (n+8) := by
    intro s
    convert g 3 (by decide) (by omega) s using 1
    unfold n D; ring
  have h4 : ¬ Sq (D a 1 4) → Sq (n+12) := by
    intro s
    convert g 4 (by decide) (by omega) s using 1
    unfold n D; ring
  have f := sep a 1 2 (by omega) (by decide) (by omega) (by decide) (by decide)
  have j := sep a 1 3 (by omega) (by decide) (by omega) (by decide) (by decide)
  have k := sep14 a ha
  have l := sep a 2 3 (by omega) (by decide) (by omega) (by decide) (by decide)
  have m := sep a 2 4 (by omega) (by decide) (by omega) (by decide) (by decide)
  have o := sep a 3 4 (by omega) (by decide) (by omega) (by decide) (by decide)
  by_cases s : Sq (D a 1 1)
  · exact fourTest n (h2 (f s)) (h3 (j s)) (h4 (k s))
  by_cases t : Sq (D a 1 2)
  · exact last4 n (h1 s) (h3 (l t)) (h4 (m t))
  by_cases u : Sq (D a 1 3)
  · exact first4 n (h1 s) (h2 t) (h4 (o u))
  exact fourSq n (h1 s) (h2 t) (h3 u)

end PalSolve

namespace PalSolve

theorem sqResidue (x : ℤ) : ∃ y : ℤ, x^2 = 4*y ∨ x^2 = 4*y+1 := by
  obtain ⟨z,hz⟩ : ∃ z : ℤ, x = 2*z ∨ x = 2*z+1 := ⟨x/2,by omega⟩
  rcases hz with rfl|rfl
  · exact ⟨z^2,Or.inl (by ring)⟩
  · exact ⟨z^2+z,Or.inr (by ring)⟩

theorem pell (a : ℤ) (ha : 2 ≤ a) (s : Sq (D a 1 2)) : ∃ k : ℤ, a = 2*k+1 := by
  obtain ⟨x,_,ex⟩ := s
  let n := (2*a-1).toNat
  have en : (n : ℤ) = 2*a-1 := Int.toNat_of_nonneg (by omega)
  have e : x*x + 1 = 2*(n : ℤ)^2 := by unfold D at ex; rw [en]; linarith
  have hs : IsSquare (-1 : ZMod n) := by
    have h := congrArg (fun z : ℤ => (z : ZMod n)) e
    push_cast at h
    rw [ZMod.natCast_self] at h
    refine ⟨(x : ZMod n), ?_⟩
    linear_combination -h
  obtain ⟨u,v,h⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
  have hn : (n : ℤ) = (u : ℤ)^2+(v : ℤ)^2 := by exact_mod_cast h
  obtain ⟨i,hi⟩ := sqResidue u
  obtain ⟨j,hj⟩ := sqResidue v
  exact ⟨a/2,by omega⟩

theorem three (a b : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b) : Sol (a+1) (b+1) 3 := by
  by_cases s : Sq (D a 1 2)
  · obtain ⟨k,hk⟩ := pell a ha s
    have irr : Irreducible (P a 2 2) := by
      apply criterion _ _ _ (by omega) (by decide) (by decide) _ (.inr (.inr (by omega)))
      · rw [show D a 2 2 = D a 1 2 + 3 by unfold D; ring]
        exact diff3 _ (by unfold D; nlinarith) s
      · intro d hd hd' _
        apply isUnit_of_dvd_one
        simpa only [show a - 2*k = 1 by omega] using dvd_sub hd (dvd_mul_of_dvd_left hd' k)
    exact ⟨a,2,2,1,b-1,1,by omega,by decide,by decide,le_rfl,by omega,le_rfl,irr,
      mon _ _ (by omega) le_rfl (monOne _ (by omega)),rfl,by omega,rfl⟩
  exact ⟨a,1,2,1,b,1,by omega,le_rfl,by decide,le_rfl,by omega,le_rfl,
    mid _ _ (by omega) (by decide) s, mon _ _ (by omega) le_rfl (monOne _ (by omega)),
    rfl,by omega,rfl⟩

end PalSolve

namespace PalSolve

theorem minus4 (b : ℤ) (hb : 2 ≤ b) (s : Sq (D 1 b 3)) : b = 2 := by
  have h := plusFour _ s (by rw [show D 1 b 3 + 4 = b^2 by unfold D; ring]; apply square)
  unfold D at h
  nlinarith

theorem prim23 (d : ℤ) (h : d ∣ 2) (k : d ∣ 3) : IsUnit d :=
  isUnit_of_dvd_one (show d ∣ (3:ℤ)-2 from dvd_sub k h)

theorem four (a b : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b) : Sol (a+1) (b+1) 4 := by
  by_cases ha' : a = 2
  · subst a
    have irr : Irreducible (P 2 b 3) := by
      refine criterion _ _ _ (by decide) (by omega) (by decide)
        (fun d h _ k => prim23 d h k) (.inr (.inr (by decide))) ?_
      intro s
      rw [show D 2 b 3 = b^2+8 by unfold D; ring] at s
      have := plusEight _ (square b) s
      nlinarith
    exact ⟨2,b,3,1,1,1,by decide,by omega,by decide,le_rfl,le_rfl,le_rfl,irr,
      mon _ _ le_rfl le_rfl (monOne _ le_rfl),rfl,rfl,rfl⟩
  by_contra h
  have g := block a b 4 ha hb h
  have s : Sq (D a 1 3) := by
    by_contra hn
    exact monOne b (by omega) (g 3 (by decide) (by decide) hn)
  have u : ¬ Sq (D a 1 1) := fun t => sep a 1 3 (by omega) (by decide)
    (by omega) (by decide) (by decide) t s
  have eb := minus4 b hb (g 1 (by decide) (by decide) u)
  subst b
  have irr : Irreducible (P a 2 3) := by
    refine criterion _ _ _ (by omega) (by decide) (by decide)
      (fun d _ h k => prim23 d h k) (.inr (.inr (by omega))) ?_
    rw [show D a 2 3 = D a 1 3 + 3 by unfold D; ring]
    apply diff3 _ _ s
    unfold D
    nlinarith
  exact h ⟨a,2,3,1,1,1,by omega,by decide,by decide,le_rfl,le_rfl,le_rfl,irr,
    mon _ _ le_rfl le_rfl (monOne _ le_rfl),rfl,rfl,rfl⟩

end PalSolve

namespace PalSolve

theorem smallTwo (b C : ℤ) (hb : 2 ≤ b) (hc : 5 ≤ C) : Sol (2+1) (b+1) C := by
  by_contra h
  have g := block 2 b C (by decide) hb h
  have s := g 2 (by decide) (by omega)
    (between (x := 4) (by decide) (by decide) (by decide))
  by_cases h5 : C = 5
  · subst C
    have eb := minus4 b hb s
    subst b
    have irr : Irreducible (P 2 2 1) :=
      criterion _ _ _ (by decide) (by decide) le_rfl (fun _ _ _ k => isUnit_of_dvd_one k)
        (.inr (.inr (by decide))) (between (x := 5) (by decide) (by decide) (by decide))
    have j : Irreducible (P 1 1 4) := by
      apply mon _ _ le_rfl (by decide)
      rintro ⟨x,_,e⟩
      unfold D at e
      nlinarith
    exact h ⟨2,2,1,1,1,4,by decide,by decide,le_rfl,le_rfl,le_rfl,by decide,irr,j,rfl,rfl,rfl⟩
  have t := g 5 (by decide) (by omega) (by rintro ⟨x,_,e⟩; unfold D at e; nlinarith)
  by_cases h6 : C = 6
  · subst C
    exact monOne b (by omega) t
  have u := g 6 (by decide) (by omega) (by rintro ⟨x,_,e⟩; unfold D at e; nlinarith)
  rw [show D 1 b (C-6) = D 1 b (C-5)+4 by unfold D; ring] at u
  have z := plusFour _ t u
  obtain ⟨x,_,e⟩ := s
  unfold D at z e
  nlinarith

theorem smallThree (b C : ℤ) (hb : 2 ≤ b) (hc : 5 ≤ C) : Sol (3+1) (b+1) C := by
  by_contra h
  have g := block 3 b C (by decide) hb h
  have s := g 1 (by decide) (by omega)
    (between (x := 7) (by decide) (by decide) (by decide))
  have t := g 3 (by decide) (by omega)
    (between (x := 6) (by decide) (by decide) (by decide))
  rw [show D 1 b (C-3) = D 1 b (C-1)+8 by unfold D; ring] at t
  have z := plusEight _ s t
  by_cases h5 : C = 5
  · subst C
    have eb : b = 3 := by unfold D at z; nlinarith
    subst b
    have irr : Irreducible (P 3 3 2) :=
      criterion _ _ _ (by decide) (by decide) (by decide) (fun d k _ l => prim23 d l k)
        (.inr (.inr (by decide))) (between (x := 7) (by decide) (by decide) (by decide))
    have j : Irreducible (P 1 1 3) := by
      apply mon _ _ le_rfl (by decide)
      rintro ⟨x,_,e⟩
      unfold D at e
      nlinarith
    exact h ⟨3,3,2,1,1,3,by decide,by decide,by decide,le_rfl,le_rfl,by decide,irr,j,rfl,rfl,rfl⟩
  have u := g 5 (by decide) (by omega)
    (between (x := 3) (by decide) (by decide) (by decide))
  rw [show D 1 b (C-5) = 17 by unfold D at z ⊢; linarith] at u
  exact between (x := 4) (by decide) (by decide) (by decide) u

end PalSolve

theorem Conjectures.Goldbach.AgfPolyPalindromicPosQuarticInteriorThreeConjecture : (by
  classical
  exact
    let pal4 : ℤ → ℤ → ℤ → Polynomial ℤ := fun a b c =>
      Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 3 +
      Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a
    ∀ A B C : ℤ, 3 ≤ A → 3 ≤ B → 3 ≤ C →
      ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
        1 ≤ a₁ ∧ 1 ≤ b₁ ∧ 1 ≤ c₁ ∧ 1 ≤ a₂ ∧ 1 ≤ b₂ ∧ 1 ≤ c₂ ∧
        Irreducible (pal4 a₁ b₁ c₁) ∧ Irreducible (pal4 a₂ b₂ c₂) ∧
        a₁ + a₂ = A ∧ b₁ + b₂ = B ∧ c₁ + c₂ = C) := by
  intro pal4 A B C hA hB hC
  let a := A-1
  let b := B-1
  have ha : 2 ≤ a := by unfold a; omega
  have hb : 2 ≤ b := by unfold b; omega
  change PalSolve.Sol A B C
  rw [show A = a+1 by unfold a; omega, show B = b+1 by unfold b; omega]
  by_cases h : C = 3
  · subst C
    exact PalSolve.three a b ha hb
  by_cases h' : C = 4
  · subst C
    exact PalSolve.four a b ha hb
  rcases (show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with e|e|e
  · rw [e]
    exact PalSolve.smallTwo b C hb (by omega)
  · rw [e]
    exact PalSolve.smallThree b C hb (by omega)
  · exact PalSolve.large a b C e hb (by omega)
