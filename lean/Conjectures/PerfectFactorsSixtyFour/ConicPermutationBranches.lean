import Mathlib
namespace Con59
open Finset Function
abbrev K := ZMod 59
instance : Fact (Nat.Prime 59) := ⟨by decide⟩
lemma gen : ∀ a : K, a ≠ 0 → a ≠ 1 → a ≠ -1 → ∃ j : Fin 59, a ^ j.val = 4 := by
  decide +kernel
lemma split59 : ∀ x : K, x ≠ 0 → ∃ j : Fin 59, x = 4^j.val ∨ x = -(4^j.val) := by
  decide +kernel
lemma nsq : ∀ y : K, y^2 ≠ (-1:K) ∧ y^2 ≠ 2 ∧ y^2 ≠ -3 := by decide +kernel

lemma char2 : (2:K) ≠ 0 := by decide
lemma char4 : (4:K) ≠ 0 := by decide
lemma zero0 : (∑ _ : K, (1:K)) = 0 := by
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
lemma zero1 : (∑ x : K, x) = 0 := by
  have h := Equiv.sum_comp (Equiv.neg K) (fun x => x)
  change (∑ x : K, -x) = _ at h
  rw [sum_neg_distrib] at h
  apply (mul_eq_zero.mp (show 2 * (∑ x : K,x) = 0 by linear_combination -h)).resolve_left char2
lemma zero2 : (∑ x : K, x^2) = 0 := by
  have h := Equiv.sum_comp (Equiv.mulLeft₀ (2:K) char2) (fun x => x^2)
  change (∑ x : K,(2*x)^2) = _ at h
  simp only [mul_pow,← mul_sum] at h
  exact (mul_eq_zero.mp (show ((2:K)^2-1) * (∑ x : K,x^2) = 0 by
    linear_combination h)).resolve_left (by decide)
lemma constzero (b : K) : (∑ _ : K,b) = 0 := by
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

variable {W : K → K}
lemma sumW (hp : Bijective fun x => x + W x) : (∑ x, W x) = 0 := by
  have h := Equiv.sum_comp (Equiv.ofBijective _ hp) (fun x => x)
  change (∑ x, (x+W x)) = ∑ x : K,x at h
  simpa [sum_add_distrib] using h

lemma extend (hp : Bijective fun x => x + W x) (hm : Bijective fun x => x - W x)
    {A B C D E F : K}
    (h : ∀ x : K, x ≠ 0 → A*W x^2+(B*x+C)*W x+D*x^2+E*x+F=0) :
    ∀ x : K, A*W x^2+(B*x+C)*W x+D*x^2+E*x+F=0 := by
  have h1 := Equiv.sum_comp (Equiv.ofBijective _ hp) (fun x => x^2)
  have h2 := Equiv.sum_comp (Equiv.ofBijective _ hm) (fun x => x^2)
  change (∑ x, (x+W x)^2) = ∑ x : K,x^2 at h1
  change (∑ x, (x-W x)^2) = ∑ x : K,x^2 at h2
  simp only [add_sq,sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,zero2] at h1 h2
  have h3 : (∑ x, W x^2) = 0 := by
    apply (mul_eq_zero.mp (show 2 * (∑ x, W x^2) = 0 by linear_combination h1 + h2)).resolve_left char2
  have h4 : (∑ x, x*W x) = 0 := by
    apply (mul_eq_zero.mp (show 4 * (∑ x, x*W x) = 0 by linear_combination h1 - h2)).resolve_left char4
  intro x
  by_cases hx : x = 0
  · subst x
    have h5 : (∑ y, (A*W y^2+(B*y+C)*W y+D*y^2+E*y+F)) = 0 := by
      simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,h3,h4,sumW hp,zero2,
        constzero,mul_zero,add_zero]
      rw [zero_add,← Finset.mul_sum,zero1,mul_zero]
    rw [sum_eq_single 0 (fun y _ hy => h y hy) (by simp)] at h5
    exact h5
  exact h x hx

lemma bad : ∀ a : K, a ≠ 0 → ∃ t : K, (1+a*t^2)^29 = -1 := by decide +kernel
lemma good : ∀ y : K, (y^2)^29 ≠ -1 := by decide +kernel

lemma sympoly (a b c r : K) (hr : 2*a*r+b=0) (t : K) :
    a*(r+t)^2+b*(r+t)+c = a*r^2+b*r+c+a*t^2 := by
  linear_combination t * hr

lemma disc (a b c : K) (f : K → K)
    (hf : ∀ x, f x ^ 2 = a*x^2+b*x+c) :
    ∃ u v : K, ∀ x, f x ^ 2 = (u*x+v)^2 := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      exact ⟨0,f 0,fun x => by simp [hf]⟩
    · let t := (-1-c)/b
      have he : b*t = -1-c := mul_div_cancel₀ _ hb
      exact ((nsq (f t)).1 (by rw [hf];linear_combination he)).elim
  let r := -b/(2*a)
  have hr : 2*a*r+b = 0 := by
    rw [show 2*a*r = -b from mul_div_cancel₀ _ (mul_ne_zero char2 ha)]
    ring
  have hs (t : K) : f (r+t)^2 = f r^2 + a*t^2 := by
    rw [hf,hf,sympoly a b c r hr]
  have hz : f r = 0 := by
    by_contra h
    obtain ⟨t,ht⟩ := bad (a/f r^2) (div_ne_zero ha (pow_ne_zero _ h))
    apply good (f (r+t)/f r)
    rw [div_pow,hs,add_div,div_self (pow_ne_zero _ h),div_mul_eq_mul_div] at *
    exact ht
  have hu : f (r+1)^2 = a := by simp [hs,hz]
  refine ⟨f (r+1), -f (r+1)*r, fun x => ?_⟩
  have hx := hs (x-r)
  rw [add_sub_cancel,hz,zero_pow (by decide : 2 ≠ 0),zero_add] at hx
  rw [hx,← hu]
  ring

lemma affine (hw : ∀ x, W x ≠ 0) (a b : K) (h : ∀ x, W x = a*x+b) :
    ∀ x, W x = W 0 := by
  have ha : a = 0 := by
    by_contra ha
    apply hw (-b/a)
    rw [h,mul_div_cancel₀ _ ha,neg_add_cancel]
  simp [h,ha]

lemma off (hp : Bijective fun x => x + W x) (r a b : K)
    (h : ∀ x, x ≠ r → W x = a*x+b) : ∀ x, W x = a*x+b := by
  have hs : (∑ x, (W x - (a*x+b))) = 0 := by
    rw [sum_sub_distrib,sumW hp,sum_add_distrib,← mul_sum,zero1,constzero]
    ring
  rw [sum_eq_single r (fun x _ hx => sub_eq_zero.mpr (h x hx)) (by simp)] at hs
  exact fun x => if he : x = r then he.symm ▸ sub_eq_zero.mp hs else h x he

lemma degenerate (hw : ∀ x, W x ≠ 0) (hp : Bijective fun x => x + W x)
    {B C D E F : K} (hn : B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0 ∨ F ≠ 0)
    (h : ∀ x : K, (B*x+C)*W x+D*x^2+E*x+F=0) : ∀ x, W x = W 0 := by
  by_cases hb : B = 0
  · subst B
    simp only [zero_mul,zero_add] at h
    by_cases hc : C = 0
    · subst C
      have h0 := h 0
      have h1 := h 1
      have h2 := h (-1)
      have hd := (mul_eq_zero.mp (show 2*D=0 by linear_combination h1+h2-2*h0)).resolve_left char2
      have he := (mul_eq_zero.mp (show 2*E=0 by linear_combination h1-h2)).resolve_left char2
      have hf : F=0 := by simpa using h0
      simp [hd,he,hf] at hn
    have hd : D = 0 := by
      by_contra hd
      let r := (C-E)/(2*D)
      have hr : 2*D*r = C-E := mul_div_cancel₀ _ (mul_ne_zero char2 hd)
      have he : r+1+W (r+1) = r-1+W (r-1) := by
        apply mul_left_cancel₀ hc
        linear_combination h (r+1) - h (r-1) - 2 * hr
      have hr' : r+1=r-1 := hp.1 he
      exact char2 (by linear_combination hr')
    subst D
    apply affine hw (-E/C) (-F/C)
    intro x
    field_simp
    linear_combination h x
  let r := -C/B
  have hr : B*r+C=0 := by rw [show B*r = -C from mul_div_cancel₀ _ hb];ring
  apply affine hw (-D/B) (-(D*r+E)/B)
  apply off hp r
  intro x hx
  have h0 := h r
  rw [hr,zero_mul,zero_add] at h0
  field_simp
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  linear_combination h x - h0 - W x * hr

lemma parallel (hw : ∀ x, W x ≠ 0) (hp : Bijective fun x => x + W x)
    (a c d : K) (h : ∀ x, W x = a*x+c ∨ W x = a*x+d) :
    ∀ x, W x = W 0 := by
  by_cases hcd : c = d
  · subst d;exact affine hw a c (by simpa using h)
  by_cases ha : 1+a=0
  · obtain ⟨x,hx⟩ := hp.2 (if c = 0 ∨ d = 0 then c+d+1 else 0)
    have hz : ∀ x, x+W x = c ∨ x+W x = d := by
      intro y
      rcases h y with hy|hy
      · left; linear_combination hy + y * ha
      · right; linear_combination hy + y * ha
    have hh (y : K) : y = c ∨ y = d := by
      obtain ⟨t,ht⟩ := hp.2 y
      exact ht ▸ hz t
    have ht := hh 0
    have hu := hh 1
    have hv := hh 2
    have h10 : (0:K) ≠ 1 := by decide
    have h20 : (0:K) ≠ 2 := by decide
    have h21 : (1:K) ≠ 2 := by decide
    grind
  by_cases hh : ∃ x, W x = a*x+c
  · obtain ⟨x,hx⟩ := hh
    let z := (c-d)/(1+a)
    have hz : z ≠ 0 := div_ne_zero (sub_ne_zero.mpr hcd) ha
    have he : (1+a)*z = c-d := mul_div_cancel₀ _ ha
    have hv (n : ℕ) : W (x+n*z) = a*(x+n*z)+c := by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rcases h (x+↑(n+1)*z) with hy|hy
        · exact hy
        exfalso
        push_cast at hy
        have hc : x+(n+1:K)*z = x+n*z := by
          apply hp.1
          dsimp only
          linear_combination hy - ih + he
        exact hz (by linear_combination hc)
    apply affine hw a c
    intro y
    have h1 := hv ((y-x)/z).val
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hz,add_sub_cancel] at h1
    exact h1
  exact affine hw a d (fun x => (h x).resolve_left (fun e => hh ⟨x,e⟩))

lemma orbit {Y : K → K} {a b : K} (hab : a ≠ b)
    (h : ∀ x, Y x = a*x ∨ Y x = b*x)
    (hp : Injective fun x => x + Y x)
    (hm : Injective fun x => x - Y x)
    (x : K) (hx : x ≠ 0) (ha : Y x = a*x) :
    ∀ j : ℕ, Y (4^j*x) = a*(4^j*x) := by
  by_cases h' : ∃ t, t ≠ 0 ∧ Y t = b*t
  swap
  · intro j
    rcases h (4^j*x) with ht|ht
    · exact ht
    exact (h' ⟨_,mul_ne_zero (pow_ne_zero _ char4) hx,ht⟩).elim
  obtain ⟨t,ht,hb⟩ := h'
  have h0 : Y 0 = 0 := by simpa using h 0
  obtain ⟨s,hs,hi,he⟩ : ∃ s : K, s ≠ 0 ∧ Injective (fun y => y+s*Y y) ∧
      1+s*a ≠ -(1+s*b) := by
    by_cases he : 1+a = -(1+b)
    · refine ⟨-1,by decide,by simpa [sub_eq_add_neg] using hm,?_⟩
      intro hf
      exact char4 (by linear_combination he + hf)
    · exact ⟨1,one_ne_zero,by simpa using hp,by simpa using he⟩
  have hn (z m : K) (hz : z ≠ 0) (hy : Y z = m*z) : 1+s*m ≠ 0 := by
    intro eq
    apply hz
    apply hi
    dsimp only
    rw [h0,hy]
    linear_combination z * eq
  have hb0 := hn t b ht hb
  let g := (1+s*a)/(1+s*b)
  have hg : g ≠ 0 := div_ne_zero (hn x a hx ha) hb0
  have hge : g * (1+s*b) = 1+s*a := div_mul_cancel₀ _ hb0
  have hg1 : g ≠ 1 := by
    intro h1
    rw [h1] at hge
    apply hab
    apply mul_left_cancel₀ hs
    linear_combination -hge
  have hg2 : g ≠ -1 := by
    intro h2
    rw [h2] at hge
    apply he
    linear_combination -hge
  have hv (l : ℕ) : Y (g^l*x) = a*(g^l*x) := by
    induction l with
    | zero => simpa using ha
    | succ l ih =>
      rcases h (g^(l+1)*x) with hy|hy
      · exact hy
      have hz : g^(l+1)*x = g^l*x := by
        apply hi
        dsimp only
        rw [hy,ih,pow_succ]
        linear_combination g^l*x*hge
      have hnx := mul_ne_zero (pow_ne_zero l hg) hx
      apply False.elim
      apply hg1
      apply mul_right_cancel₀ hnx
      rw [pow_succ] at hz
      linear_combination hz
  obtain ⟨l,hl⟩ := gen g hg hg1 hg2
  intro j
  rw [← hl,← pow_mul]
  exact hv _

lemma classify (hw : ∀ x, W x ≠ 0) (hp : Bijective fun x => x + W x)
    (hm : Bijective fun x => x - W x) (a b c d : K)
    (hs : ∀ x, W x = a*x+c ∨ W x = b*x+d) :
    (by classical exact ((∀ x, W x = W 0) ∨
       ∃ r e h m n : ZMod 59,
         e = W r ∧ e ≠ 0 ∧ m ≠ n ∧ r + e * h = 0 ∧
         (let Z := fun t : ZMod 59 =>
            1 + (if (∃ y : ZMod 59, y ^ 2 = t) then m else n) * t
          (∀ t, W (r + e * t) = e * Z t) ∧
          (∀ t, Z t ≠ 0) ∧
          Function.Bijective (fun t => t + Z t) ∧
          Function.Bijective (fun t => t - Z t)))) := by
  classical
  by_cases hab : a=b
  · subst b; exact Or.inl (parallel hw hp a c d hs)
  let r := (d-c)/(a-b)
  let e := W r
  have he : e ≠ 0 := hw _
  have hr : (a-b)*r = d-c := mul_div_cancel₀ _ (sub_ne_zero.mpr hab)
  have hc : e = a*r+c ∧ e = b*r+d := by
    unfold e
    rcases hs r with h|h
    · exact ⟨h,by linear_combination h + hr⟩
    · exact ⟨by linear_combination h - hr,h⟩
  let Y := fun x => (W (r+e*x)-e)/e
  have hy (x : K) : W (r+e*x) = e*(1+Y x) := by
    dsimp only [Y];rw [mul_add,mul_div_cancel₀ _ he];ring
  have hY (x : K) : Y x = a*x ∨ Y x = b*x := by
    rcases hs (r+e*x) with h|h
    · left;apply mul_left_cancel₀ he;linear_combination h - hy x - hc.1
    · right;apply mul_left_cancel₀ he;linear_combination h - hy x - hc.2
  have hi : Injective fun x => x + Y x := by
    intro x y hh
    have hu : r+e*x = r+e*y := by
      apply hp.1
      dsimp only at *
      linear_combination e*hh + hy x - hy y
    exact mul_left_cancel₀ he (add_left_cancel hu)
  have hj : Injective fun x => x - Y x := by
    intro x y hh
    have hu : r+e*x = r+e*y := by
      apply hm.1
      dsimp only at *
      linear_combination e*hh - hy x + hy y
    exact mul_left_cancel₀ he (add_left_cancel hu)
  have orb (x : K) (hx : x ≠ 0) (i : ℕ) : Y (4^i*x) = 4^i*Y x := by
    rcases hY x with h|h
    · rw [orbit hab hY hi hj x hx h i,h];ring
    · rw [orbit (Ne.symm hab) (fun t => (hY t).symm) hi hj x hx h i,h];ring
  let m := Y 1
  let n := -Y (-1)
  let Z := fun t : K => 1+(if (∃ y : K, y^2=t) then m else n)*t
  have hz (x : K) : Z x = 1+Y x := by
    dsimp only [Z]
    congr 1
    by_cases hx : x = 0
    · subst x
      have h := hY 0
      symm;simpa using h
    obtain ⟨j,hj'|hj'⟩ := split59 x hx
    · subst x
      rw [ite_eq_left (show ∃ y : K, y^2=4^j.val from ⟨2^j.val,by
        rw [← pow_mul,mul_comm,pow_mul];norm_num⟩)]
      have h := orb 1 one_ne_zero j.val
      rw [mul_one] at h
      rw [h,mul_comm]
    · subst x
      have hns : ¬∃ y : K, y^2= -(4^j.val) := by
        rintro ⟨y,hy'⟩
        apply (nsq (y/2^j.val)).1
        rw [div_pow,show ((2:K)^j.val)^2 = 4^j.val by rw [← pow_mul,mul_comm,pow_mul];norm_num,
          hy',neg_div,div_self (pow_ne_zero _ char4)]
      rw [ite_eq_right hns]
      have h := orb (-1) (by decide) j.val
      rw [mul_neg_one] at h
      rw [h]
      dsimp only [n]
      ring
  have hrep (x : K) : W (r+e*x) = e * Z x := by rw [hz,hy]
  by_cases hmn : m = n
  · left
    apply affine hw n (e-n*r)
    intro x
    have h := hrep ((x-r)/e)
    rw [mul_div_cancel₀ _ he,add_sub_cancel] at h
    dsimp only [Z] at h
    rw [hmn,ite_self] at h
    rw [h];field_simp;ring
  right
  refine ⟨r,e,-r/e,m,n,rfl,he,hmn,by rw [mul_div_cancel₀ _ he]; ring, hrep,?_,?_,?_⟩
  · intro t ht
    exact hw (r+e*t) ((hrep t).trans (by rw [show Z t = 0 from ht,mul_zero]))
  · change Bijective fun t => t + Z t
    apply Finite.injective_iff_bijective.mp
    intro x y h
    dsimp only at h
    rw [hz,hz] at h
    apply hi;dsimp;linear_combination h
  · change Bijective fun t => t - Z t
    apply Finite.injective_iff_bijective.mp
    intro x y h
    dsimp only at h
    rw [hz,hz] at h
    apply hj;dsimp;linear_combination h

end Con59
open Con59
theorem Conjectures.PerfectFactorsSixtyFour.ConicPermutationBranches : (by
    classical
    exact ∀ W : ZMod 59 → ZMod 59,
      (∀ x, W x ≠ 0) →
      Function.Bijective (fun x => x + W x) →
      Function.Bijective (fun x => x - W x) →
      (∃ A B C D E F : ZMod 59,
        (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0 ∨ F ≠ 0) ∧
        ∀ x : ZMod 59, x ≠ 0 →
          A * (W x) ^ 2 + (B * x + C) * W x + D * x ^ 2 + E * x + F = 0) →
      ((∀ x, W x = W 0) ∨
       ∃ r e h m n : ZMod 59,
         e = W r ∧ e ≠ 0 ∧ m ≠ n ∧ r + e * h = 0 ∧
         (let Z := fun t : ZMod 59 =>
            1 + (if (∃ y : ZMod 59, y ^ 2 = t) then m else n) * t
          (∀ t, W (r + e * t) = e * Z t) ∧
          (∀ t, Z t ≠ 0) ∧
          Function.Bijective (fun t => t + Z t) ∧
          Function.Bijective (fun t => t - Z t)))) := by
  intro W hw hp hm h
  obtain ⟨A,B,C,D,E,F,hn,hq⟩ := h
  have he := extend hp hm hq
  by_cases ha : A = 0
  · subst A
    simp only [zero_mul,zero_add] at he
    exact Or.inl (degenerate hw hp (hn.resolve_left (by simp)) he)
  obtain ⟨u,v,hf⟩ := disc (B^2-4*A*D) (2*B*C-4*A*E) (C^2-4*A*F)
    (fun x => 2*A*W x+B*x+C) (by
      intro x
      linear_combination 4*A*he x)
  have ha2 : 2*A ≠ 0 := mul_ne_zero char2 ha
  refine classify hw hp hm ((u-B)/(2*A)) ((-u-B)/(2*A)) ((v-C)/(2*A)) ((-v-C)/(2*A)) ?_
  intro x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf x) with hx|hx
  · left
    apply mul_left_cancel₀ ha2
    rw [mul_add,← mul_assoc (2*A),mul_div_cancel₀ _ ha2,mul_div_cancel₀ _ ha2]
    linear_combination hx
  · right
    apply mul_left_cancel₀ ha2
    rw [mul_add,← mul_assoc (2*A),mul_div_cancel₀ _ ha2,mul_div_cancel₀ _ ha2]
    linear_combination hx

