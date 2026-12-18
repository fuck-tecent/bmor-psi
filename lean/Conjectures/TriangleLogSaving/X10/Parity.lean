import Conjectures.TriangleLogSaving.X10.BlockApproxX

noncomputable section
namespace X10
open Finset Polynomial
open scoped Classical

private theorem quad_congrW2 (n : ℕ) {f g : ℕ → ℕ → ℝ}
    (hh : ∀ x < n, ∀ y < n, f x y = g x y) : quad n f = quad n g := by
  unfold quad
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  exact hh x (mem_range.mp hx) y (mem_range.mp hy)

private theorem quad_zeroW2 (n : ℕ) : quad n (fun _ _ => 0) = 0 := by
  simp [quad]

private theorem quad_scaleW2 (n : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    quad n (fun x y => c * f x y) = c * quad n f := by
  simp [quad, Finset.mul_sum]

private theorem quad_doubleW2 (L : ℕ) (f : ℕ → ℕ → ℝ) :
    quad (2*L) f = (quad L f + quad L (fun x y => f x (L+y))) +
      (quad L (fun x y => f (L+x) y) + quad L (fun x y => f (L+x) (L+y))) := by
  rw [two_mul]
  unfold quad
  simp only [Finset.sum_range_add, Finset.sum_add_distrib]
  ring

private theorem translate_testW2 (k a x : ℕ) (hx : x < 2^k) (A : Finset ℕ) (u : ℕ → Bool) :
    (∀ i ∈ A, (2^k*a+x).testBit i = u i) ↔
    (∀ i ∈ A.filter (fun j => j < k), x.testBit i = u i) ∧
    (∀ i ∈ A, k ≤ i → a.testBit (i-k) = u i) := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨hA,hlt⟩ := mem_filter.mp hi
      simpa only [Nat.testBit_two_pow_mul_add a hx i, ite_eq_left hlt] using h i hA
    · intro i hi hil
      simpa only [Nat.testBit_two_pow_mul_add a hx i, ite_eq_right (not_lt.mpr hil)] using h i hi
  · rintro ⟨hlo,hhi⟩ i hi
    rw [Nat.testBit_two_pow_mul_add a hx i]
    split_ifs with hh
    · exact hlo i (mem_filter.mpr ⟨hi,hh⟩)
    · exact hhi i hi (le_of_not_gt hh)

private theorem translatedBitsW2 (L k d : ℕ) (hL : L = 2^k) (E : ℕ → ℕ → ℝ)
    (he : Bits L d E) (a b : ℕ) (A B : Finset ℕ) (hAB : A.card+B.card ≤ d)
    (u v : ℕ → Bool) :
    quad L (fun x y =>
      if (∀ i ∈ A, (L*a+x).testBit i = u i) ∧ (∀ j ∈ B, (L*b+y).testBit j = v j)
      then E x y else 0) = 0 := by
  let A' := A.filter (fun j => j < k)
  let B' := B.filter (fun j => j < k)
  have hAB' : A'.card + B'.card ≤ d := calc
    A'.card+B'.card ≤ A.card+B.card := Nat.add_le_add
      (card_le_card (filter_subset _ _)) (card_le_card (filter_subset _ _))
    _ ≤ d := hAB
  let hxhi := ∀ i ∈ A, k ≤ i → a.testBit (i-k) = u i
  let hyhi := ∀ i ∈ B, k ≤ i → b.testBit (i-k) = v i
  by_cases hh : hxhi ∧ hyhi
  · apply Eq.trans _ (he A' B' hAB' u v)
    apply quad_congrW2
    intro x hx y hy
    have tx := translate_testW2 k a x (hL ▸ hx) A u
    have ty := translate_testW2 k b y (hL ▸ hy) B v
    simp only [hL,tx,ty]
    change (if (_ ∧ hxhi) ∧ (_ ∧ hyhi) then E x y else 0) = _
    simp only [hh.1, hh.2, and_true]
    rfl
  · apply Eq.trans _ (quad_zeroW2 L)
    apply quad_congrW2
    intro x hx y hy
    have tx := translate_testW2 k a x (hL ▸ hx) A u
    have ty := translate_testW2 k b y (hL ▸ hy) B v
    simp only [hL,tx,ty]
    change (if (_ ∧ hxhi) ∧ (_ ∧ hyhi) then E x y else 0) = 0
    exact ite_eq_right (fun hp => hh ⟨hp.1.2,hp.2.2⟩)

private theorem translatedMomentsW2 (L q : ℕ) (E : ℕ → ℕ → ℝ)
    (he : Moments L q E) (a b : ℕ) (k : ℤ) (p : ℝ[X]) (hp : p.natDegree ≤ q) :
    quad L (fun x y => if ((L*a+x:ℕ):ℤ)-(L*b+y:ℕ)=k
      then E x y * p.eval (((L*a+x:ℕ):ℝ)+(L*b+y:ℕ)) else 0) = 0 := by
  let C' : ℝ := (L:ℝ)*a+(L:ℝ)*b
  let p' := p.comp (X+C C')
  have hp' : p'.natDegree ≤ q := by
    exact (natDegree_comp_le).trans (by simpa using hp)
  apply Eq.trans _ (he (k-((L:ℤ)*a-(L:ℤ)*b)) p' hp')
  apply quad_congrW2
  intro x _ y _
  have htest : (((L*a+x:ℕ):ℤ)-(L*b+y:ℕ)=k) ↔
      (x:ℤ)-y=k-((L:ℤ)*a-(L:ℤ)*b) := by
    simp only [Nat.cast_add,Nat.cast_mul]
    omega
  have harg : ((L*a+x:ℕ):ℝ)+(L*b+y:ℕ) = ((x:ℝ)+y)+C' := by
    simp only [C', Nat.cast_add, Nat.cast_mul]
    ring
  simp only [htest, harg, p', Polynomial.eval_comp, eval_add, eval_X, eval_C]

private def outerFnW2 (L : ℕ) (E : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  (-1:ℝ)^(x/L+y/L+1)*E (x % L) (y % L)

private theorem outerAtW2 (L : ℕ) (hL : 0 < L) (E : ℕ → ℕ → ℝ)
    (a b x y : ℕ) (hx : x < L) (hy : y < L) :
    outerFnW2 L E (L*a+x) (L*b+y) = (-1:ℝ)^(a+b+1)*E x y := by
  unfold outerFnW2
  simp only [Nat.mul_add_div hL, Nat.mul_add_mod, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.add_zero]

theorem outer (M L d q : ℕ) (hM : M = 2*L) (hp : ∃ k : ℕ, L = 2^k)
    (E : ℕ → ℕ → ℝ) (he : Inner L d q E) : ∃ F, Lifted M d q F := by
  obtain ⟨k,hk⟩ := hp
  obtain ⟨habs,hbits,hmom,htri⟩ := he
  have hl : 0 < L := hk ▸ by positivity
  let F := outerFnW2 L E
  have hat := outerAtW2 L hl E
  have htot : quad L E = 0 := by simpa using hbits ∅ ∅ (by simp) (fun _ => false) (fun _ => false)
  have h00 (x y : ℕ) (hx : x < L) (hy : y < L) : F x y = - E x y := by
    simpa [F] using hat 0 0 x y hx hy
  have h01 (x y : ℕ) (hx : x < L) (hy : y < L) : F x (L+y) = E x y := by
    simpa [F] using hat 0 1 x y hx hy
  have h10 (x y : ℕ) (hx : x < L) (hy : y < L) : F (L+x) y = E x y := by
    simpa [F] using hat 1 0 x y hx hy
  have h11 (x y : ℕ) (hx : x < L) (hy : y < L) : F (L+x) (L+y) = - E x y := by
    simpa [F, pow_succ] using hat 1 1 x y hx hy
  have hfx (x : ℕ) (hx : x < L) : ∀ y < L, F x y + F x (L+y) = 0 := by
    intro y hy
    simp [h00 x y hx hy,h01 x y hx hy]
  have hfx' (x : ℕ) (hx : x < L) : ∀ y < L, F (L+x) y + F (L+x) (L+y) = 0 := by
    intro y hy
    simp [h10 x y hx hy,h11 x y hx hy]
  have hfy (x : ℕ) (hx : x < L) : ∀ y < L, F y x + F (L+y) x = 0 := by
    intro y hy
    simp [h00 y x hy hx,h10 y x hy hx]
  have hfy' (x : ℕ) (hx : x < L) : ∀ y < L, F y (L+x) + F (L+y) (L+x) = 0 := by
    intro y hy
    simp [h01 y x hy hx,h11 y x hy hx]
  have hsum (g : ℕ → ℝ) (hg : ∀ y < L, g y + g (L+y) = 0) :
      ∑ y ∈ range M, g y = 0 := by
    rw [hM, two_mul, sum_range_add, ← sum_add_distrib]
    calc
      _ = ∑ y ∈ range L, (0:ℝ) := sum_congr rfl (fun y hy => hg y (mem_range.mp hy))
      _ = 0 := by simp
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ y _
    simp only [F, outerFnW2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact habs _ (Nat.mod_lt _ hl) _ (Nat.mod_lt _ hl)
  · intro x hx
    by_cases hb : x < L
    · exact ⟨hsum _ (hfx x hb), hsum _ (hfy x hb)⟩
    · have hb' : L+(x-L)=x := Nat.add_sub_of_le (le_of_not_gt hb)
      have hs : x-L<L := by omega
      rw [← hb']
      exact ⟨hsum _ (hfx' _ hs), hsum _ (hfy' _ hs)⟩
  · intro A B hAB u v
    let C (x y : ℕ) : Prop := (∀ i ∈ A, x.testBit i=u i) ∧ (∀ j ∈ B, y.testBit j=v j)
    change quad M (fun x y => if C x y then F x y else 0) = 0
    have hb (a b : ℕ) :
        quad L (fun x y => if C (L*a+x) (L*b+y) then F (L*a+x) (L*b+y) else 0) = 0 := calc
      _ = quad L (fun x y => (-1:ℝ)^(a+b+1)*
          (if C (L*a+x) (L*b+y) then E x y else 0)) := by
        apply quad_congrW2
        intro x hx y hy
        rw [show F (L*a+x) (L*b+y) = _ from hat a b x y hx hy]
        split_ifs <;> simp
      _ = 0 := by rw [quad_scaleW2, translatedBitsW2 L k d hk E hbits a b A B hAB u v, mul_zero]
    rw [hM, quad_doubleW2]
    simpa using show
        (quad L (fun x y => if C (L*0+x) (L*0+y) then F (L*0+x) (L*0+y) else 0) +
          quad L (fun x y => if C (L*0+x) (L*1+y) then F (L*0+x) (L*1+y) else 0)) +
        (quad L (fun x y => if C (L*1+x) (L*0+y) then F (L*1+x) (L*0+y) else 0) +
          quad L (fun x y => if C (L*1+x) (L*1+y) then F (L*1+x) (L*1+y) else 0)) = 0 by
      rw [hb 0 0,hb 0 1,hb 1 0,hb 1 1]; norm_num
  · intro k' p hdeg
    let C (x y : ℕ) : Prop := (x:ℤ)-y=k'
    change quad M (fun x y => if C x y then F x y * p.eval ((x:ℝ)+y) else 0) = 0
    let J := fun x y => if C x y then F x y * p.eval ((x:ℝ)+y) else 0
    have hb (a b : ℕ) : quad L (fun x y => J (L*a+x) (L*b+y)) = 0 := calc
      _ = quad L (fun x y => (-1:ℝ)^(a+b+1)*
          (if C (L*a+x) (L*b+y) then E x y * p.eval ((((L*a+x:ℕ):ℝ))+(L*b+y:ℕ)) else 0)) := by
        apply quad_congrW2
        intro x hx y hy
        simp only [J, show F (L*a+x) (L*b+y) = _ from hat a b x y hx hy]
        split_ifs <;> simp [mul_assoc]
      _ = 0 := by rw [quad_scaleW2, translatedMomentsW2 L q E hmom a b k' p hdeg, mul_zero]
    change quad M J = 0
    rw [hM,quad_doubleW2]
    simpa using show
        (quad L (fun x y => J (L*0+x) (L*0+y)) + quad L (fun x y => J (L*0+x) (L*1+y))) +
        (quad L (fun x y => J (L*1+x) (L*0+y)) + quad L (fun x y => J (L*1+x) (L*1+y))) = 0 by
      rw [hb 0 0,hb 0 1,hb 1 0,hb 1 1]; norm_num
  · have htr : tr M F = 2 * tr L E := by
      unfold tr
      rw [hM, quad_doubleW2]
      have s00 : quad L (fun x y => if x+y<2*L then F x y else 0) = -quad L E := by
        rw [← neg_one_mul (quad L E), ← quad_scaleW2]
        apply quad_congrW2
        intro x hx y hy
        rw [ite_eq_left (by omega), h00 x y hx hy]
        simp
      have s01 : quad L (fun x y => if x+(L+y)<2*L then F x (L+y) else 0) =
          quad L (fun x y => if x+y<L then E x y else 0) := by
        apply quad_congrW2
        intro x hx y hy
        simp only [h01 x y hx hy, show (x+(L+y)<2*L) ↔ (x+y<L) by omega]
      have s10 : quad L (fun x y => if (L+x)+y<2*L then F (L+x) y else 0) =
          quad L (fun x y => if x+y<L then E x y else 0) := by
        apply quad_congrW2
        intro x hx y hy
        simp only [h10 x y hx hy, show ((L+x)+y<2*L) ↔ (x+y<L) by omega]
      have s11 : quad L (fun x y => if (L+x)+(L+y)<2*L then F (L+x) (L+y) else 0) = 0 := by
        apply Eq.trans _ (quad_zeroW2 L)
        apply quad_congrW2
        intro x _ y _
        exact ite_eq_right (by omega)
      rw [s00,s01,s10,s11,htot]
      ring
    rw [htr, hM, Nat.cast_mul, Nat.cast_ofNat]
    have heq : ((2:ℝ)*L)^2/(2*(2:ℝ)^d) = 2*((L:ℝ)^2/(2:ℝ)^d) := by ring
    rw [heq]
    linarith


private theorem sum_blocksW2 (f : ℕ → ℝ) (a m : ℕ) :
    ∑ i ∈ range (a*m), f i = ∑ c ∈ range a, ∑ x ∈ range m, f (c*m+x) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private def bsignW2 (p n : ℕ) : ℝ :=
  ∏ j ∈ range p, if n.testBit j then -1 else 1

private theorem bsign_absW2 (p n : ℕ) : |bsignW2 p n| = 1 := by
  simp only [bsignW2, abs_prod]
  apply prod_eq_one
  intro j _
  cases n.testBit j <;> simp

private theorem bsign_xorW2 (p n j : ℕ) (hj : j < p) :
    bsignW2 p (n ^^^ 2^j) = -bsignW2 p n := by
  have hj' : j ∈ range p := mem_range.mpr hj
  unfold bsignW2
  rw [← prod_erase_mul _ _ hj', ← prod_erase_mul _ _ hj']
  have hprod : (∏ i ∈ (range p).erase j, if (n ^^^ 2^j).testBit i then (-1:ℝ) else 1) =
      ∏ i ∈ (range p).erase j, if n.testBit i then -1 else 1 := by
    apply prod_congr rfl
    intro i hi
    have hne : j ≠ i := (mem_erase.mp hi).1.symm
    simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false_iff_not.mpr hne, Bool.xor_false]
  rw [hprod]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true]
  cases n.testBit j <;> simp

private theorem bsign_reflectW2 (p c : ℕ) (hc : c < 2^p) :
    bsignW2 p c * bsignW2 p (2^p-1-c) = (-1:ℝ)^p := by
  have heq : 2^p-1-c = 2^p-(c+1) := by omega
  rw [heq]
  unfold bsignW2
  rw [← prod_mul_distrib]
  calc
    _ = ∏ _j ∈ range p, (-1:ℝ) := by
      apply prod_congr rfl
      intro j hj
      simp only [Nat.testBit_two_pow_sub_succ hc, decide_eq_true (mem_range.mp hj), Bool.true_and]
      cases c.testBit j <;> norm_num
    _ = _ := by simp

private theorem chunk_bit_eqW2 (p k b c j x i : ℕ)
    (hc : c < 2^p) (hx : x < 2^k) (hj : j < p) (hi : i ≠ k+j) :
    ((b*2^p)*2^k+c*2^k+x).testBit i =
      ((b*2^p)*2^k+(c ^^^ 2^j)*2^k+x).testBit i := by
  have hpj : 2^j < (2:ℕ)^p := Nat.pow_lt_pow_right (by decide) hj
  have hc' : c ^^^ 2^j < 2^p := Nat.xor_lt_two_pow hc hpj
  rw [show b*2^p*2^k+c*2^k+x = 2^k*(2^p*b+c)+x by ring,
    show b*2^p*2^k+(c ^^^ 2^j)*2^k+x = 2^k*(2^p*b+(c ^^^ 2^j))+x by ring]
  simp only [Nat.testBit_two_pow_mul_add _ hx]
  split_ifs with hlow
  · rfl
  · simp only [Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ hc']
    split_ifs with h
    · have hne : j ≠ i-k := by omega
      simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false_iff_not.mpr hne, Bool.xor_false]
    · rfl

private theorem sum_xor_zeroW2 (p j : ℕ) (hj : j < p) (f : ℕ → ℝ)
    (hf : ∀ c < 2^p, f (c ^^^ 2^j) = -f c) :
    ∑ c ∈ range (2^p), f c = 0 := by
  have hn : 2^j < (2:ℕ)^p := Nat.pow_lt_pow_right (by decide) hj
  have ht {c : ℕ} (hc : c ∈ range (2^p)) : c ^^^ 2^j ∈ range (2^p) :=
    mem_range.mpr (Nat.xor_lt_two_pow (mem_range.mp hc) hn)
  have heq : (∑ c ∈ range (2^p), f (c ^^^ 2^j)) = ∑ c ∈ range (2^p), f c := by
    refine Finset.sum_bij' (fun c _ => c ^^^ 2^j) (fun c _ => c ^^^ 2^j)
      (fun c hc => ht hc) (fun c hc => ht hc) ?_ ?_ (fun _ _ => rfl)
    · intro c _
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · intro c _
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have heq' : (∑ c ∈ range (2^p), f (c ^^^ 2^j)) =
      ∑ c ∈ range (2^p), -f c := sum_congr rfl (fun _ hc => hf _ (mem_range.mp hc))
  rw [heq',sum_neg_distrib] at heq
  linarith

private theorem free_digitW2 (r k : ℕ) (A B : Finset ℕ) (hAB : A.card+B.card ≤ 2*r) :
    (∃ j < r+1, k+j ∉ A) ∨ (∃ j < r+1, k+j ∉ B) := by
  by_contra! hf
  let R := (range (r+1)).image (fun j => k+j)
  have hR : R.card = r+1 := by
    simpa only [R,card_range] using card_image_of_injective (range (r+1))
      (show Function.Injective (fun j : ℕ => k+j) from fun _ _ h => Nat.add_left_cancel h)
  have ha : R ⊆ A := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hf.1 j (mem_range.mp hj)
  have hb : R ⊆ B := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hf.2 j (mem_range.mp hj)
  have hl := card_le_card ha
  have hr := card_le_card hb
  omega

private def sqSignW2 (p c d : ℕ) : ℝ := (-1:ℝ)^p * bsignW2 p c * bsignW2 p d

private theorem sqSign_absW2 (p c d : ℕ) : |sqSignW2 p c d| = 1 := by
  simp [sqSignW2,abs_mul,abs_pow,bsign_absW2]

private theorem sqSign_reflectW2 (p c d : ℕ) (hc : c < 2^p) (heq : c+d+1 = 2^p) :
    sqSignW2 p c d = 1 := by
  have hd : d = 2^p-1-c := by omega
  rw [hd,sqSignW2,mul_assoc,bsign_reflectW2 p c hc,← mul_pow]
  norm_num

private def arrayFnW2 (p m : ℕ) (E : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  let s := 2^p*m
  if s ≤ x ∧ x < s+s ∧ s+s ≤ y ∧ y < s+s+s then
    sqSignW2 p ((x-s)/m) ((y-(s+s))/m) * E ((x-s) % m) ((y-(s+s)) % m)
  else 0

private theorem block_boundW2 (a m c u : ℕ) (hc : c < a) (hu : u < m) :
    c*m+u < a*m := calc
  _ < c*m+m := Nat.add_lt_add_left hu _
  _ = (c+1)*m := by ring
  _ ≤ a*m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hc)

private theorem array_atW2 (p m : ℕ) (hm : 0 < m) (E : ℕ → ℕ → ℝ)
    (c d x y : ℕ) (hc : c < 2^p) (hd : d < 2^p) (hx : x < m) (hy : y < m) :
    arrayFnW2 p m E (2^p*m+(c*m+x)) (2^p*m+2^p*m+(d*m+y)) =
    sqSignW2 p c d * E x y := by
  have hc' := block_boundW2 _ _ _ _ hc hx
  have hd' := block_boundW2 _ _ _ _ hd hy
  unfold arrayFnW2
  dsimp only
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have modc : (c*m+x) % m = x := by
    rw [mul_comm c m, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have modd : (d*m+y) % m = y := by
    rw [mul_comm d m,Nat.mul_add_mod,Nat.mod_eq_of_lt hy]
  have divc : (c*m+x)/m = c := by
    rw [mul_comm c m,Nat.mul_add_div hm,Nat.div_eq_of_lt hx,Nat.add_zero]
  have divd : (d*m+y)/m = d := by
    rw [mul_comm d m,Nat.mul_add_div hm,Nat.div_eq_of_lt hy,Nat.add_zero]
  rw [modc,modd,divc,divd]



private theorem array_formulaW2 (L p m : ℕ) (hL : L = 4*2^p*m) (hm : 0 < m)
    (E f : ℕ → ℕ → ℝ) :
    quad L (fun x y => arrayFnW2 p m E x y * f x y) =
    ∑ c ∈ range (2^p), ∑ d ∈ range (2^p),
      sqSignW2 p c d * quad m (fun u v => E u v *
        f (2^p*m+(c*m+u)) (2^p*m+2^p*m+(d*m+v))) := by
  let s := 2^p*m
  let g := fun x y => arrayFnW2 p m E x y * f x y
  have hsL : L = 4*s := by rw [hL]; unfold s; ring
  have hxsub : Ico s (s+s) ⊆ range L := by
    intro x hx
    have := (mem_Ico.mp hx).2
    exact mem_range.mpr (by omega)
  have hysub : Ico (s+s) (s+s+s) ⊆ range L := by
    intro y hy
    have := (mem_Ico.mp hy).2
    exact mem_range.mpr (by omega)
  have hrect : quad L g = ∑ x ∈ Ico s (s+s), ∑ y ∈ Ico (s+s) (s+s+s), g x y := by
    symm
    unfold quad
    calc
      _ = ∑ x ∈ Ico s (s+s), ∑ y ∈ range L, g x y := by
        apply sum_congr rfl
        intro x _
        apply sum_subset hysub
        intro y _ hy
        have hz : ¬(s ≤ x ∧ x < s+s ∧ s+s ≤ y ∧ y < s+s+s) :=
          fun h => hy (mem_Ico.mpr ⟨h.2.2.1,h.2.2.2⟩)
        change (if s ≤ x ∧ x < s+s ∧ s+s ≤ y ∧ y < s+s+s then _ else _) * _ = 0
        rw [ite_eq_right hz,zero_mul]
      _ = _ := by
        apply sum_subset hxsub
        intro x _ hx
        have hz (y : ℕ) : ¬(s ≤ x ∧ x < s+s ∧ s+s ≤ y ∧ y < s+s+s) :=
          fun h => hx (mem_Ico.mpr ⟨h.1,h.2.1⟩)
        have hg (y : ℕ) : g x y = 0 := by
          change (if s ≤ x ∧ x < s+s ∧ s+s ≤ y ∧ y < s+s+s then _ else _) * _ = 0
          rw [ite_eq_right (hz y),zero_mul]
        simp only [hg,sum_const_zero]
  change quad L g = _
  rw [hrect]
  simp only [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  change (∑ x ∈ range (2^p*m), ∑ y ∈ range (2^p*m), g (s+x) (s+s+y)) = _
  simp only [sum_blocksW2]
  apply sum_congr rfl
  intro c hc
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← quad_scaleW2]
  unfold quad
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  change (arrayFnW2 p m E (s+(c*m+u)) (s+s+(d*m+v))) * _ = _
  rw [array_atW2 p m hm E c d u v (mem_range.mp hc) (mem_range.mp hd) (mem_range.mp hu)
    (mem_range.mp hv),mul_assoc]

private theorem shiftedCyl_leftW2 (p k c j d x y : ℕ) (hc : c < 2^p) (hx : x < 2^k)
    (hj : j < p) (A B : Finset ℕ) (hf : k+j ∉ A) (u v : ℕ → Bool) :
    cyl A B u v
      (2^p*2^k+((c ^^^ 2^j)*2^k+x))
      (2^p*2^k+2^p*2^k+(d*2^k+y)) =
    cyl A B u v
      (2^p*2^k+(c*2^k+x))
      (2^p*2^k+2^p*2^k+(d*2^k+y)) := by
  have htest : ∀ i ∈ A,
      (2^p*2^k+((c ^^^ 2^j)*2^k+x)).testBit i =
      (2^p*2^k+(c*2^k+x)).testBit i := by
    intro i hi
    have hne : i ≠ k+j := fun h => hf (h ▸ hi)
    simpa only [one_mul,add_assoc] using (chunk_bit_eqW2 p k 1 c j x i hc hx hj hne).symm
  have heq : (∀ i ∈ A, (2^p*2^k+((c ^^^ 2^j)*2^k+x)).testBit i = u i) ↔
      (∀ i ∈ A, (2^p*2^k+(c*2^k+x)).testBit i = u i) :=
    ⟨fun h i hi => (htest i hi).symm.trans (h i hi),
      fun h i hi => (htest i hi).trans (h i hi)⟩
  simp only [cyl,heq]

private theorem shiftedCyl_rightW2 (p k c j d x y : ℕ) (hd : d < 2^p) (hy : y < 2^k)
    (hj : j < p) (A B : Finset ℕ) (hf : k+j ∉ B) (u v : ℕ → Bool) :
    cyl A B u v
      (2^p*2^k+(c*2^k+x))
      (2^p*2^k+2^p*2^k+((d ^^^ 2^j)*2^k+y)) =
    cyl A B u v
      (2^p*2^k+(c*2^k+x))
      (2^p*2^k+2^p*2^k+(d*2^k+y)) := by
  have htest : ∀ i ∈ B,
      (2^p*2^k+2^p*2^k+((d ^^^ 2^j)*2^k+y)).testBit i =
      (2^p*2^k+2^p*2^k+(d*2^k+y)).testBit i := by
    intro i hi
    have hne : i ≠ k+j := fun h => hf (h ▸ hi)
    simpa only [two_mul,add_mul,one_mul,add_assoc] using
      (chunk_bit_eqW2 p k 2 d j y i hd hy hj hne).symm
  have heq : (∀ i ∈ B, (2^p*2^k+2^p*2^k+((d ^^^ 2^j)*2^k+y)).testBit i = v i) ↔
      (∀ i ∈ B, (2^p*2^k+2^p*2^k+(d*2^k+y)).testBit i = v i) :=
    ⟨fun h i hi => (htest i hi).symm.trans (h i hi),
      fun h i hi => (htest i hi).trans (h i hi)⟩
  simp only [cyl,heq]

private theorem array_cylW2 (L r k : ℕ) (hL : L = 4*2^(r+1)*2^k)
    (E : ℕ → ℕ → ℝ) (A B : Finset ℕ) (hAB : A.card+B.card ≤ 2*r) (u v : ℕ → Bool) :
    quad L (fun x y => arrayFnW2 (r+1) (2^k) E x y * cyl A B u v x y) = 0 := by
  rw [array_formulaW2 L (r+1) (2^k) hL (by positivity)]
  let p := r+1
  let J := fun c d => sqSignW2 p c d * quad (2^k) (fun x y => E x y *
      cyl A B u v (2^p*2^k+(c*2^k+x)) (2^p*2^k+2^p*2^k+(d*2^k+y)))
  change ∑ c ∈ range (2^p), ∑ d ∈ range (2^p), J c d = 0
  rcases free_digitW2 r k A B hAB with ⟨j,hj,hA⟩|⟨j,hj,hB⟩
  · apply sum_xor_zeroW2 p j hj
    intro c hc
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro d _
    have hs : sqSignW2 p (c ^^^ 2^j) d = -sqSignW2 p c d := by
      simp only [sqSignW2,bsign_xorW2 p c j hj]
      ring
    unfold J
    rw [hs, neg_mul]
    apply congrArg (fun z : ℝ => -(sqSignW2 p c d * z))
    apply quad_congrW2
    intro x hx y _
    rw [shiftedCyl_leftW2 p k c j d x y hc hx hj A B hA u v]
  · refine (sum_congr rfl (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    intro c _
    apply sum_xor_zeroW2 p j hj
    intro d hd
    have hs : sqSignW2 p c (d ^^^ 2^j) = -sqSignW2 p c d := by
      simp only [sqSignW2,bsign_xorW2 p d j hj]
      ring
    unfold J
    rw [hs, neg_mul]
    apply congrArg (fun z : ℝ => -(sqSignW2 p c d * z))
    apply quad_congrW2
    intro x _ y hy
    rw [shiftedCyl_rightW2 p k c j d x y hd hy hj A B hB u v]




private def triangleMaskW2 (L x y : ℕ) : ℝ := if x+y<L then 1 else 0

private theorem array_cell_trW2 (L p m : ℕ) (hL : L = 4*2^p*m)
    (E : ℕ → ℕ → ℝ) (hzero : quad m E = 0) (c d : ℕ) :
    quad m (fun x y => E x y *
      triangleMaskW2 L (2^p*m+(c*m+x)) (2^p*m+2^p*m+(d*m+y))) =
      if c+d+1=2^p then tr m E else 0 := by
  let a := 2^p
  have ht (x y : ℕ) : (a*m+(c*m+x))+(a*m+a*m+(d*m+y)) < L ↔
      (c+d)*m+(x+y)< a*m := by
    rw [hL]
    change (a*m+(c*m+x))+(a*m+a*m+(d*m+y)) < 4*a*m ↔ _
    have h1 : (a*m+(c*m+x))+(a*m+a*m+(d*m+y)) =
        3*(a*m)+((c+d)*m+(x+y)) := by ring
    rw [h1,Nat.mul_assoc]
    omega
  by_cases hcd : c+d+1=a
  · have ht' : c+d+1=2^p := hcd
    rw [ite_eq_left ht']
    apply quad_congrW2
    intro x _ y _
    unfold triangleMaskW2
    have htest : (c+d)*m+(x+y)< a*m ↔ x+y< m := by
      have heq : (c+d)*m+m = a*m := calc
        _ = (c+d+1)*m := by ring
        _ = _ := by rw [hcd]
      omega
    change _ = if x+y < m then E x y else 0
    by_cases hb : x+y < m
    · rw [ite_eq_left ((ht x y).mpr (htest.mpr hb)), ite_eq_left hb, mul_one]
    · rw [ite_eq_right (fun hp => hb (htest.mp ((ht x y).mp hp))), ite_eq_right hb,
        mul_zero]
  · have ht' : ¬c+d+1=2^p := hcd
    rw [ite_eq_right ht']
    rcases lt_or_gt_of_ne hcd with hlt|hgt
    · apply Eq.trans _ hzero
      apply quad_congrW2
      intro x hx y hy
      have hsmall : (c+d)*m+(x+y)< a*m := calc
        _ < (c+d)*m+2*m := by omega
        _ = (c+d+2)*m := by ring
        _ ≤ a*m := Nat.mul_le_mul_right m (by omega)
      simp only [triangleMaskW2]
      rw [ite_eq_left ((ht x y).mpr hsmall),mul_one]
    · apply Eq.trans _ (quad_zeroW2 m)
      apply quad_congrW2
      intro x _ y _
      have hb : a*m ≤ (c+d)*m := Nat.mul_le_mul_right m (by omega)
      have hfalse : ¬(c+d)*m+(x+y)< a*m := by omega
      simp only [triangleMaskW2]
      rw [ite_eq_right (fun hq => hfalse ((ht x y).mp hq)),mul_zero]

private theorem array_trW2 (L p m : ℕ) (hL : L = 4*2^p*m) (hp : 0 < m)
    (E : ℕ → ℕ → ℝ) (hzero : quad m E = 0) :
    tr L (arrayFnW2 p m E) = ((2^p:ℕ):ℝ) * tr m E := by
  have hstart : tr L (arrayFnW2 p m E) =
      quad L (fun x y => arrayFnW2 p m E x y * triangleMaskW2 L x y) := by
    unfold tr
    apply quad_congrW2
    intro x _ y _
    unfold triangleMaskW2
    split_ifs <;> simp
  rw [hstart,array_formulaW2 L p m hL hp]
  calc
    _ = ∑ c ∈ range (2^p), tr m E := by
      apply sum_congr rfl
      intro c hc
      let d := 2^p-1-c
      have hd : d ∈ range (2^p) := mem_range.mpr (by have := mem_range.mp hc; unfold d; omega)
      have hcd : c+d+1=2^p := by have := mem_range.mp hc; unfold d; omega
      refine (Finset.sum_eq_single_of_mem d hd ?_).trans ?_
      · intro d' _ hne
        have hh : c+d'+1 ≠ 2^p := by
          intro h
          exact hne (by omega)
        simp only [array_cell_trW2 L p m hL E hzero c d', ite_eq_right hh,mul_zero]
      · simp only [array_cell_trW2 L p m hL E hzero c d,ite_eq_left hcd,
          sqSign_reflectW2 p c d (mem_range.mp hc) hcd,one_mul]
    _ = _ := by simp

theorem parity_array (L r m t h : ℕ) (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hm : m = 4*t*h) (hL : L = 4*2^(r+1)*m) (hp : ∃ k : ℕ, m = 2^k)
    (E : ℕ → ℕ → ℝ) (he : CoreWitness m t h E) :
    ∃ F, ArrayWitness L (2*r) t h F := by
  have hm0 : 0 < m := by rw [hm]; positivity
  let F := arrayFnW2 (r+1) m E
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x _ y _
    unfold F arrayFnW2
    dsimp only
    split_ifs with H
    · rw [abs_mul,sqSign_absW2,one_mul]
      exact he.1 _ (Nat.mod_lt _ hm0) _ (Nat.mod_lt _ hm0)
    · simp
  · intro f hf
    unfold W at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨A,B,hAB,u,v,rfl⟩ := hg
      obtain ⟨k,hk⟩ := hp
      have hkL : L = 4*2^(r+1)*2^k := by rw [← hk,hL]
      simpa only [F,hk] using array_cylW2 L r k hkL E A B hAB u v
    | zero => simp [quad]
    | add x y _ _ hx hy =>
      simpa only [quad, Pi.add_apply, mul_add, sum_add_distrib, add_zero] using congrArg₂ (·+·) hx hy
    | smul a x _ hx =>
      calc
        _ = a * quad L (fun i j => F i j * x i j) := by
          rw [← quad_scaleW2]
          apply quad_congrW2
          intro i _ j _
          change F i j*(a*x i j) = a*(F i j*x i j)
          ring
        _ = 0 := by rw [hx,mul_zero]
  · dsimp only [F]
    rw [array_trW2 L (r+1) m hL hm0 E he.2.1]
    have heq : (L:ℝ)*h/16 = ((2^(r+1):ℕ):ℝ)*((m:ℝ)*h/4) := by
      rw [hL]
      push_cast
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left he.2.2.1 (by positivity)
  · intro G δ hδ hG
    dsimp only [F]
    rw [array_formulaW2 L (r+1) m hL hm0]
    exact block_approx (2^(r+1)) L m t h hL E he (sqSignW2 (r+1))
      (sqSign_absW2 (r+1)) G δ hδ hG

end X10
end
