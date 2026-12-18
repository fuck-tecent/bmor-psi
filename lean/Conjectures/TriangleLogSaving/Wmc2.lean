import Mathlib

/- Fourth moments for a Bernoulli polynomial of degree two, followed
by a multiscale estimate for the sums over antidiagonals. -/
namespace RandomTriangle
open Finset
noncomputable section

private def wt (p : ℝ) (s Y : Finset ℕ) := p^Y.card * (1-p)^(s.card-Y.card)
private def ev (p : ℝ) (s : Finset ℕ) (f : Finset ℕ → ℝ) := ∑ Y ∈ s.powerset, wt p s Y * f Y
private def v (p : ℝ) (a : ℕ → ℝ) (Y : Finset ℕ) (i : ℕ) :=
  (if i ∈ Y then a i else 0) - p*a i

private lemma wpos {p : ℝ} (hp : 0 < p) (hq : p < 1) (s Y : Finset ℕ) :
    0 ≤ wt p s Y := by unfold wt; have := sub_pos.mpr hq; positivity
private lemma wsum (p : ℝ) (s : Finset ℕ) : ∑ Y ∈ s.powerset, wt p s Y = 1 := by
  unfold wt
  rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

private lemma two (p x y : ℝ) (hp : 0 < p) (hq : p < 1) :
    (1-p)*(x-p*y)^4 + p*(x+(1-p)*y)^4 ≤ x^4 + 8*x^2*y^2+3*y^4 := by
  have h (z : ℝ) (hz : |z| ≤ |y|) :
      (x+z)^4 ≤ x^4 + 4*x^3*z + 8*x^2*y^2 + 3*y^4 := by
    have h2 : z^2 ≤ y^2 := sq_le_sq.mpr hz
    nlinarith [sq_nonneg (x*z-z^2), mul_le_mul_of_nonneg_left h2 (sq_nonneg x),
      pow_le_pow_left₀ (sq_nonneg _) h2 2]
  have h1 := h (-p*y) (by rw [abs_mul, abs_neg,abs_of_pos hp]; exact mul_le_of_le_one_left (abs_nonneg _) hq.le)
  have h2 := h ((1-p)*y) (by rw [abs_mul,abs_of_pos (sub_pos.mpr hq)]; exact mul_le_of_le_one_left (abs_nonneg _) (by linarith))
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hq.le),
    mul_le_mul_of_nonneg_left h2 hp.le]

private lemma step {p : ℝ} (hp : 0 < p) (hq : p < 1) {s : Finset ℕ} {i : ℕ} (hi : i ∉ s)
    (F f g : Finset ℕ → ℝ) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h0 : ∀ Y ∈ s.powerset, F Y = f Y - p*g Y)
    (h1 : ∀ Y ∈ s.powerset, F (insert i Y) = f Y + (1-p)*g Y)
    (hf : ev p s (fun Y => f Y ^ 4) ≤ A^2)
    (hg : ev p s (fun Y => g Y ^ 4) ≤ B^2) :
    ev p (insert i s) (fun Y => F Y ^ 4) ≤ (A+4*B)^2 := by
  have he : ev p s (fun Y => (f Y)^2*(g Y)^2) ≤ A*B := by
    have hh : (ev p s (fun Y => (f Y)^2*(g Y)^2))^2 ≤
        ev p s (fun Y => f Y^4) * ev p s (fun Y => g Y^4) := by
      unfold ev
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun Y _ => mul_nonneg (wpos hp hq s Y) (by positivity)
      · exact fun Y _ => mul_nonneg (wpos hp hq s Y) (by positivity)
      · intro Y _; exact le_of_eq (by ring)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact hh.trans (mul_le_mul hf hg (sum_nonneg fun Y _ => mul_nonneg (wpos hp hq s Y)
      (show 0 ≤ (g Y)^4 by positivity)) (sq_nonneg _))
  unfold ev at *
  dsimp only at hf hg he
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  calc
    _ ≤ ∑ Y ∈ s.powerset, wt p s Y * ((f Y)^4 + 8*(f Y)^2*(g Y)^2+3*(g Y)^4) := by
      apply sum_le_sum
      intro Y hy
      have hiy : i ∉ Y := fun h => hi (mem_powerset.mp hy h)
      have hc := card_le_card (mem_powerset.mp hy)
      dsimp only
      rw [h0 Y hy,h1 Y hy]
      have et : wt p (insert i s) Y = wt p s Y * (1-p) := by
        unfold wt
        rw [card_insert_of_notMem hi, show s.card+1-Y.card=s.card-Y.card+1 by omega,pow_succ,mul_assoc]
      have eu : wt p (insert i s) (insert i Y) = wt p s Y * p := by
        unfold wt
        rw [card_insert_of_notMem hi,card_insert_of_notMem hiy,Nat.add_sub_add_right,pow_succ]
        ring
      rw [et,eu,mul_assoc,mul_assoc (wt _ _ _) p,← mul_add]
      exact mul_le_mul_of_nonneg_left (two _ _ _ hp hq) (wpos hp hq s Y)
    _ = (∑ Y ∈ s.powerset, wt p s Y * (f Y)^4) +
        8*(∑ Y ∈ s.powerset, wt p s Y * ((f Y)^2*(g Y)^2)) +
        3*(∑ Y ∈ s.powerset, wt p s Y * (g Y)^4) := by
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl; intro Y _; ring
    _ ≤ _ := by nlinarith

private def lin (s : Finset ℕ) (x d : ℕ → ℝ) := ∑ i ∈ s, x i * d i
private def norm2 (s : Finset ℕ) (d : ℕ → ℝ) := ∑ i ∈ s, d i ^ 2
private lemma nn (s : Finset ℕ) (d : ℕ → ℝ) : 0 ≤ norm2 s d := sum_nonneg fun _ _ => sq_nonneg _
private lemma skip {i : ℕ} {s : Finset ℕ} (hi : i ∉ s) (a d : ℕ → ℝ) (p : ℝ)
    (Y : Finset ℕ) : lin s (v p a (insert i Y)) d = lin s (v p a Y) d := by
  apply sum_congr rfl
  intro j hj
  simp [v, show j ≠ i by rintro rfl; contradiction]

private lemma linear {p : ℝ} (hp : 0 < p) (hq : p < 1) (a d : ℕ → ℝ) (s : Finset ℕ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) :
    ev p s (fun Y => (lin s (v p a Y) d)^4) ≤ (4*norm2 s d)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [ev,lin,norm2]
  | @insert i s hi ih =>
    have had : (a i*d i)^2 ≤ (d i)^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using sq_le_sq.mpr (show |a i| ≤ |(1:ℝ)| by simpa using ha i (mem_insert_self _ _)))
    have hn : norm2 (insert i s) d = norm2 s d + (d i)^2 := by unfold norm2; rw [sum_insert hi,add_comm]
    rw [hn, mul_add]
    apply step hp hq hi (fun Y => lin (insert i s) (v p a Y) d)
      (fun Y => lin s (v p a Y) d) (fun _ => a i*d i) _ _ (by have := nn s d; positivity) (sq_nonneg _)
    · intro Y hy
      have hiy : i ∉ Y := fun h => hi (mem_powerset.mp hy h)
      rw [lin,sum_insert hi,show v p a Y i = -p*a i by simp [v,hiy],lin]
      ring
    · intro Y hy
      rw [lin,sum_insert hi,show v p a (insert i Y) i = (1-p)*a i by simp [v];ring]
      rw [show (∑ j ∈ s, v p a (insert i Y) j * d j) = _ from skip hi a d p Y]
      ring
    · exact ih (fun j hj => ha j (mem_insert_of_mem hj))
    · unfold ev; rw [← sum_mul, wsum, one_mul]
      nlinarith [pow_le_pow_left₀ (sq_nonneg _) had 2]

private def quad (s : Finset ℕ) (H : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :=
  ∑ i ∈ s, x i * lin s x (H i)
private def qnorm (s : Finset ℕ) (H : ℕ → ℕ → ℝ) := ∑ i ∈ s, norm2 s (H i)
private lemma qnn (s : Finset ℕ) (H : ℕ → ℕ → ℝ) : 0 ≤ qnorm s H := sum_nonneg fun _ _ => nn _ _

private lemma quadratic {p : ℝ} (hp : 0 < p) (hq : p < 1) (a : ℕ → ℝ)
    (H : ℕ → ℕ → ℝ) (hs : ∀ i j, H i j = H j i) (hd : ∀ i, H i i = 0)
    (s : Finset ℕ) (ha : ∀ i ∈ s, |a i| ≤ 1) :
    ev p s (fun Y => (quad s H (v p a Y))^4) ≤ (32*qnorm s H)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [ev,quad,qnorm]
  | @insert i s hi ih =>
    have splitq (x : ℕ → ℝ) :
        quad (insert i s) H x = quad s H x + 2*x i*lin s x (H i) := by
      unfold quad lin
      rw [sum_insert hi]
      simp_rw [sum_insert hi,hd,mul_zero,zero_add]
      simp_rw [mul_add, sum_add_distrib]
      have he : (∑ j ∈ s, x j * (x i * H j i)) = x i * ∑ j ∈ s, x j * H i j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; rw [hs j i]; ring
      rw [he]
      ring
    have splitn : qnorm (insert i s) H = qnorm s H + 2*norm2 s (H i) := by
      unfold qnorm norm2
      rw [sum_insert hi]
      simp_rw [sum_insert hi,hd,zero_pow (by decide : 2 ≠ 0),zero_add,sum_add_distrib]
      have he : (∑ j ∈ s, H j i ^ 2) = ∑ j ∈ s, H i j ^ 2 := sum_congr rfl fun j _ => by rw [hs j i]
      rw [he];ring
    rw [splitn,show 32*(qnorm s H+2*norm2 s (H i)) = 32*qnorm s H+4*(16*norm2 s (H i)) by ring]
    apply step hp hq hi (fun Y => quad (insert i s) H (v p a Y)) (fun Y => quad s H (v p a Y))
      (fun Y => 2*a i*lin s (v p a Y) (H i)) _ _ (by have := qnn s H; positivity)
      (by have := nn s (H i); positivity)
    · intro Y hy
      have hiy : i ∉ Y := fun h => hi (mem_powerset.mp hy h)
      rw [splitq,show v p a Y i = -p*a i by simp [v,hiy]]
      ring
    · intro Y hy
      have he : quad s H (v p a (insert i Y)) = quad s H (v p a Y) := by
        apply sum_congr rfl
        intro j hj
        rw [skip hi]
        simp [v,show j ≠ i by rintro rfl; contradiction]
      rw [splitq, he, skip hi,show v p a (insert i Y) i = (1-p)*a i by simp [v];ring]
      ring
    · exact ih (fun j hj => ha j (mem_insert_of_mem hj))
    · have hl := linear hp hq a (H i) s (fun j hj => ha j (mem_insert_of_mem hj))
      have h4 : (2*a i)^4 ≤ 16 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (ha i (mem_insert_self _ _)) 4
        rw [show |a i| ^ 4 = a i ^ 4 by simpa using Even.pow_abs (show Even 4 by decide) (a i)] at this
        nlinarith
      unfold ev at *
      dsimp only at *
      simp_rw [mul_pow (2*a i), ← mul_assoc, mul_comm (wt _ _ _) ((2*a i)^4),
        mul_assoc ((2*a i)^4), ← mul_sum]
      have hn : 0 ≤ ∑ Y ∈ s.powerset, wt p s Y * lin s (v p a Y) (H i) ^ 4 :=
        sum_nonneg fun Y _ => mul_nonneg (wpos hp hq s Y) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right h4 hn]

private def I (N : ℕ) := Icc 1 N
private def tri (N t : ℕ) (a : ℕ → ℝ) :=
  ∑ i ∈ Icc 1 (min N t), a i * ∑ j ∈ Icc 1 (min N (t-i)), a j
private def restrict (Y : Finset ℕ) (a : ℕ → ℝ) := fun i => if i ∈ Y then a i else 0
private def delta (N : ℕ) (p : ℝ) (a : ℕ → ℝ) (Y : Finset ℕ) (t : ℕ) :=
  tri N t (restrict Y a) - p^2*tri N t a
private def win (N h : ℕ) (a : ℕ → ℝ) (x : ℕ) := ∑ j ∈ Ioc (x-h) (min x N), a j
private def mat (t h i j : ℕ) : ℝ := if t < i+j ∧ i+j ≤ t+h then 1 else 0
private def off (t h i j : ℕ) : ℝ := if i=j then 0 else mat t h i j
private lemma ms (t h i j : ℕ) : mat t h i j = mat t h j i := by
  unfold mat; rw [add_comm i j]
private lemma offsym (t h i j : ℕ) : off t h i j = off t h j i := by
  unfold off; rw [ms t h i j]; split_ifs <;> grind
private lemma ofdiag (t h i : ℕ) : off t h i i = 0 := by simp [off]

private lemma cardI (N : ℕ) : (I N).card = N := by simp [I, Nat.card_Icc]

private lemma triform (N t : ℕ) (a : ℕ → ℝ) :
    tri N t a = ∑ i ∈ I N, ∑ j ∈ I N, if i+j ≤ t then a i*a j else 0 := by
  symm
  unfold tri
  have hi : Icc 1 (min N t) ⊆ I N := by intro i hi; simp [I] at *; omega
  apply (sum_subset hi (f := fun i => ∑ j ∈ I N, if i+j ≤ t then a i*a j else 0) ?_).symm.trans
  · apply sum_congr rfl
    intro i hi
    rw [← sum_filter, mul_sum, show (I N).filter (fun j => i+j ≤ t) = Icc 1 (min N (t-i)) by
      ext j; simp [I]; omega]
  · intro i hi hnot
    apply sum_eq_zero
    intro j hj
    simp only [I,mem_Icc] at hi hj hnot
    exact ite_eq_right (by omega)

private lemma inc (N t h : ℕ) (a : ℕ → ℝ) :
    tri N (t+h) a - tri N t a = quad (I N) (mat t h) a := by
  rw [triform,triform,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib, lin, mul_sum]
  apply sum_congr rfl
  intro j _
  unfold mat
  split_ifs <;> first | omega | ring

private lemma expand (s : Finset ℕ) (H : ℕ → ℕ → ℝ) (hs : ∀ i j, H i j = H j i)
    (x a : ℕ → ℝ) (p : ℝ) :
    quad s H (fun i => x i+p*a i) - p^2*quad s H a =
      quad s H x + 2*p*lin s x (fun i => lin s a (H i)) := by
  have he : (∑ i ∈ s, a i * lin s x (H i)) = lin s x (fun i => lin s a (H i)) := by
    unfold lin
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [hs j i];ring
  calc
    _ = quad s H x + p*lin s x (fun i => lin s a (H i)) +
        p*(∑ i ∈ s, a i * lin s x (H i)) := by
      unfold quad
      rw [show lin s x (fun i => lin s a (H i)) = ∑ i ∈ s, x i * lin s a (H i) by rfl,
        mul_sum,mul_sum,mul_sum,← sum_sub_distrib,
        ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have hl : lin s (fun j => x j + p*a j) (H i) = lin s x (H i)+p*lin s a (H i) := by
        unfold lin
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro j _; ring
      dsimp only
      rw [hl]; ring
    _ = _ := by rw [he]; ring

private def diag (N t h : ℕ) (x : ℕ → ℝ) := ∑ i ∈ I N, x i^2 * mat t h i i
private lemma separation (N t h : ℕ) (x : ℕ → ℝ) :
    quad (I N) (mat t h) x = quad (I N) (off t h) x + diag N t h x := by
  unfold quad diag
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have he : lin (I N) x (mat t h i) = lin (I N) x (off t h i) + x i * mat t h i i := by
    unfold lin
    conv_rhs => rhs; rw [← sum_ite_eq_of_mem (s:=I N) i (fun j => x j*mat t h i j) hi]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : i=j <;> simp [off,h]
  rw [he]; ring

private lemma diag_bd (N t h : ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ I N, |x i| ≤ 1) :
    |diag N t h x| ≤ (h:ℝ) := by
  let J := (I N).filter fun i => t < i+i ∧ i+i ≤ t+h
  have hcard : J.card ≤ h := by
    have he : J.image (fun i => i+i) ⊆ Ioc t (t+h) :=
      by intro j hj; obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; exact mem_Ioc.mpr (mem_filter.mp hi).2
    have hc := card_le_card he
    rw [card_image_of_injective _ (by intro i j hij; dsimp only at hij; omega), Nat.card_Ioc,
      Nat.add_sub_cancel_left] at hc
    exact hc
  have he : diag N t h x = ∑ i ∈ J, x i ^ 2 := by
    simp [diag, J, sum_filter, mat]
  rw [he,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  apply le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i hi => ?_))
  · simpa using (show (J.card:ℝ) ≤ h by exact_mod_cast hcard)
  · simpa using sq_le_sq.mpr (show |x i| ≤ |(1:ℝ)| by simpa using hx i (mem_filter.mp hi).1)

private lemma inc_form (N t h : ℕ) (p : ℝ) (a : ℕ → ℝ) (Y : Finset ℕ) :
    delta N p a Y (t+h)-delta N p a Y t = quad (I N) (off t h) (v p a Y)
    + diag N t h (v p a Y) + 2*p*lin (I N) (v p a Y) (fun i => lin (I N) a (mat t h i)) := by
  have he : restrict Y a = fun i => v p a Y i+p*a i := by ext i; simp [restrict,v]
  unfold delta
  rw [sub_sub_sub_comm, ← mul_sub, inc,inc,he,expand _ _ (ms t h),separation]

private def energy (N : ℕ) (B : ℝ) (a : ℕ → ℝ) :=
  ∀ h : ℕ, 1 ≤ h → h ≤ N → (∑ x ∈ I (2*N), (win N h a x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2

private lemma qbound (N t h : ℕ) : qnorm (I N) (off t h) ≤ (N:ℝ)*h := by
  apply le_trans (sum_le_sum (g:=fun _ => (h:ℝ)) (fun i _ => ?_))
  · rw [sum_const, nsmul_eq_mul, cardI]
  · let J := (I N).filter (fun j => t < i+j ∧ i+j ≤ t+h)
    have hc : J.card ≤ h := by
      have he : J.image (fun j => i+j) ⊆ Ioc t (t+h) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; exact mem_Ioc.mpr (mem_filter.mp hk).2
      have hw := card_le_card he
      rwa [card_image_of_injective _ (by intro i j hij; dsimp only at hij; omega),
        Nat.card_Ioc, Nat.add_sub_cancel_left] at hw
    calc
      _ ≤ ∑ j ∈ I N, if t < i+j ∧ i+j ≤ t+h then (1:ℝ) else 0 := by
        apply sum_le_sum; intro j _; unfold off mat; split_ifs <;> norm_num
      _ = (J.card:ℝ) := sum_boole _ _
      _ ≤ _ := by exact_mod_cast hc

private lemma lbound (N t h : ℕ) (B : ℝ) (a : ℕ → ℝ) (hen : energy N B a)
    (hp : 1 ≤ h) (hh : h ≤ N) (ht : t+h ≤ 2*N) :
    norm2 (I N) (fun i => lin (I N) a (mat t h i)) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2 := by
  let J := (I N).filter fun i => i < t+h
  let f := fun i => t+h-i
  have hfk : Set.InjOn f J := by
    intro i hi j hj he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    unfold f at he
    omega
  have hfi : J.image f ⊆ I (2*N) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have := (mem_filter.mp hi).2
    exact mem_Icc.mpr (by unfold f; omega)
  have he (i : ℕ) : lin (I N) a (mat t h i) = win N h a (f i) := by
    simp only [lin,mat,mul_ite,mul_one,mul_zero,← sum_filter,win]
    rw [show (I N).filter (fun j => t < i+j ∧ i+j ≤ t+h) = Ioc (f i-h) (min (f i) N) by
      ext j; simp [I,f];omega]
  apply le_trans _ (hen _ hp hh)
  calc
    _ = ∑ i ∈ J, (win N h a (f i))^2 := by
      unfold norm2
      simp_rw [he]
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hni
      have hz : f i = 0 := by unfold f; simp [hi] at hni;omega
      simp [hz,win]
    _ = ∑ i ∈ J.image f, (win N h a i)^2 := (sum_image (f:=fun i => (win N h a i)^2) hfk).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hfi fun i _ _ => sq_nonneg _

private lemma fourth (x y z : ℝ) (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    (x+y+2*p*z)^4 ≤ 64*x^4+64*y^4+256*z^4 := by
  have h (u v : ℝ) : (u+v)^4 ≤ 8*u^4+8*v^4 := by
    have hh : (u+v)^2 ≤ 2*u^2+2*v^2 := by nlinarith [sq_nonneg (u-v)]
    nlinarith [pow_le_pow_left₀ (sq_nonneg _) hh 2, sq_nonneg (u^2-v^2)]
  have hh := pow_le_pow_left₀ hp.le hq.le 4
  nlinarith [h (x+y) (2*p*z),h x y,mul_le_mul_of_nonneg_right hh (show 0 ≤ z^4 by positivity),
    show 0 ≤ z^4 by positivity]

private lemma moment (N t h : ℕ) (B p : ℝ) (a : ℕ → ℝ) (hp : 0 < p) (hq : p < 1)
    (hen : energy N B a) (ha : ∀ i ∈ I N, |a i| ≤ 1)
    (hh : 1 ≤ h) (hN : h ≤ N) (ht : t+h ≤ 2*N) :
    ev p (I N) (fun Y => (delta N p a Y (t+h)-delta N p a Y t)^4) ≤
      66000*((N:ℝ)*h)^2 + 4096*(B*h*N*Real.log (2*(N:ℝ)/h)^2)^2 := by
  let f := fun Y => quad (I N) (off t h) (v p a Y)
  let g := fun Y => lin (I N) (v p a Y) (fun i => lin (I N) a (mat t h i))
  have hf : ev p (I N) (fun Y => f Y^4) ≤ (32*((N:ℝ)*h))^2 := by
    apply (quadratic hp hq a _ (offsym t h) (ofdiag t h) _ ha).trans
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (qnn _ _))
      (mul_le_mul_of_nonneg_left (qbound N t h) (by norm_num)) _
  have hg : ev p (I N) (fun Y => g Y^4) ≤ (4*(B*h*N*Real.log (2*(N:ℝ)/h)^2))^2 := by
    apply (linear hp hq a _ _ ha).trans
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (nn _ _))
      (mul_le_mul_of_nonneg_left (lbound N t h B a hen hh hN ht) (by norm_num)) _
  have hd (Y : Finset ℕ) : diag N t h (v p a Y)^4 ≤ ((N:ℝ)*h)^2 := by
    have hv (i : ℕ) (hi : i ∈ I N) : |v p a Y i| ≤ 1 := by
      unfold v
      split
      · rw [← one_sub_mul,abs_mul,abs_of_pos (sub_pos.mpr hq)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (ha i hi)
      · rw [zero_sub,abs_neg,abs_mul,abs_of_pos hp]
        exact (mul_le_of_le_one_left (abs_nonneg _) hq.le).trans (ha i hi)
    have he := pow_le_pow_left₀ (abs_nonneg _) (diag_bd _ t h _ hv) 4
    rw [Even.pow_abs (show Even 4 by decide)] at he
    refine he.trans ?_
    rw [show (h:ℝ)^4 = ((h:ℝ)*h)^2 by ring]
    gcongr
  calc
    _ ≤ 64*ev p (I N) (fun Y => f Y^4) + 64*((N:ℝ)*h)^2 + 256*ev p (I N) (fun Y => g Y^4) := by
      unfold ev
      conv_rhs => lhs; rhs; rw [← one_mul (64*((N:ℝ)*h)^2), ← wsum p (I N), sum_mul]
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro Y _
      dsimp only
      rw [inc_form]
      apply le_trans (mul_le_mul_of_nonneg_left (fourth _ _ _ p hp hq) (wpos hp hq _ _))
      unfold f g
      linarith only [mul_le_mul_of_nonneg_left (hd Y) (wpos hp hq (I N) Y)]
    _ ≤ _ := by nlinarith [sq_nonneg ((N:ℝ)*h)]

private def size (L j : ℕ) := 2^(L-j)
private def slots (N L j : ℕ) :=
  (range (4*2^j)).filter fun k => k*size L j + size L j ≤ 2*N
private def score (N L : ℕ) (F : ℕ → ℝ) :=
  ∑ j ∈ range (L+1), ∑ k ∈ slots N L j, ((j:ℝ)+2)^8 *
    (F (k*size L j+size L j)-F (k*size L j))^4

private lemma mulsize {L j : ℕ} (hj : j ≤ L) : 2^j*size L j = 2^L := by
  unfold size; rw [← pow_add,Nat.add_sub_of_le hj]

private lemma score_nn (N L : ℕ) (F : ℕ → ℝ) : 0 ≤ score N L F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

private lemma chain (N L : ℕ) (hL : N < 2^(L+1)) (F : ℕ → ℝ) (h0 : F 0 = 0) (R : ℝ)
    (hr : 0 < R) (hc : score N L F < R^4) (t : ℕ) (ht : t ≤ 2*N) :
    |F t| ≤ 4*R := by
  have incb (j : ℕ) (hj : j ≤ L) (k : ℕ) (hk : k*size L j + size L j ≤ 2*N) :
      |F (k*size L j+size L j)-F (k*size L j)| ≤ R/(((j:ℝ)+1)*(j+2)) := by
    have hkj : k < 4*2^j := by
      by_contra! h
      have := Nat.mul_le_mul_right (size L j) h
      rw [mul_assoc,mulsize hj] at this
      rw [pow_succ] at hL
      omega
    have hm : k ∈ slots N L j := mem_filter.mpr ⟨mem_range.mpr hkj,hk⟩
    let A := F (k*size L j+size L j)-F (k*size L j)
    have hb : ((j:ℝ)+2)^8 * A^4 < R^4 := by
      apply lt_of_le_of_lt _ hc
      unfold score
      apply le_trans _ (single_le_sum (f:=fun j => ∑ k ∈ slots N L j, ((j:ℝ)+2)^8 *
        (F (k*size L j+size L j)-F (k*size L j))^4)
        (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj)))
      exact single_le_sum (f:=fun k => ((j:ℝ)+2)^8 * (F (k*size L j+size L j)-F (k*size L j))^4) (fun _ _ => by positivity) hm
    have he : (((j:ℝ)+2)^2*|A|)^4 < R^4 := by
      rw [mul_pow,← pow_mul, Even.pow_abs (show Even 4 by decide)]
      exact hb
    have hu := lt_of_pow_lt_pow_left₀ 4 hr.le he
    apply (le_div_iff₀ (by positivity : 0 < ((j:ℝ)+1)*(j+2))).mpr
    change |A| * _ ≤ _
    nlinarith [mul_nonneg (abs_nonneg A) (by positivity : 0 ≤ (j:ℝ)+2)]
  have hrec (j : ℕ) (hj : j ≤ L) (k : ℕ) (hk : k*size L j ≤ 2*N) :
      |F (k*size L j)| ≤ 4*R - R/((j:ℝ)+2) := by
    induction j generalizing k with
    | zero =>
      have hlin (i : ℕ) (hi : i*size L 0 ≤ 2*N) : |F (i*size L 0)| ≤ i*R := by
        induction i with
        | zero => simp [h0]
        | succ i ih =>
          rw [Nat.succ_mul] at hi ⊢
          have h1 := ih (by omega)
          have h2 := incb 0 (by omega) i hi
          have h3 := abs_sub_le (F (i*size L 0+size L 0)) (F (i*size L 0)) 0
          simp only [sub_zero] at h3
          push_cast at h2 ⊢
          linarith
      have hlt : k < 4 := by
        by_contra! h
        have := Nat.mul_le_mul_right (size L 0) h
        simp only [size,Nat.sub_zero] at hk this
        rw [pow_succ] at hL
        omega
      have hk3 : (k:ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
      push_cast
      linarith [hlin k hk, mul_le_mul_of_nonneg_right hk3 hr.le]
    | succ j ih =>
      have he : size L j = 2*size L (j+1) := by
        unfold size
        rw [mul_comm,← pow_succ,show L-(j+1)+1=L-j by omega]
      have hc' : (k/2)*size L j ≤ 2*N := by
        rw [he,← mul_assoc]
        exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans hk
      have h1 := ih (by omega) (k/2) hc'
      have h2 : |F (k*size L (j+1))-F (k/2*size L j)| ≤ R/(((j:ℝ)+2)*(j+3)) := by
        rw [he,← mul_assoc]
        by_cases heq : k/2*2 = k
        · rw [heq,sub_self,abs_zero]; positivity
        · have hs : k/2*2*size L (j+1)+size L (j+1) = k*size L (j+1) := by
            rw [← Nat.succ_mul,show (k/2*2).succ=k by omega]
          have hu := incb (j+1) hj (k/2*2) (by rwa [hs])
          rw [hs] at hu
          push_cast at hu
          convert hu using 1;ring
      have ha := abs_sub_le (F (k*size L (j+1))) (F (k/2*size L j)) 0
      simp only [sub_zero] at ha
      have hb : R/(((j:ℝ)+2)*(j+3)) = R/(j+2) - R/(j+3) := by field_simp;ring
      push_cast
      rw [show (j:ℝ)+1+2=j+3 by ring]
      linarith
  have he : size L L = 1 := by simp [size]
  have hh := hrec L le_rfl t (by simpa [he] using ht)
  rw [he,mul_one] at hh
  exact hh.trans (sub_le_self _ (by positivity))

private def factor (B : ℝ) := 66000+4096*B^2
private lemma fac (B : ℝ) : 0 < factor B := by unfold factor; positivity

private lemma scale (N L j : ℕ) (h1 : 2^L ≤ N) (h2 : N < 2^(L+1)) (hj : j ≤ L)
    (B : ℝ) :
    (66000*((N:ℝ)*size L j)^2+4096*(B*size L j*N*Real.log (2*(N:ℝ)/size L j)^2)^2) ≤
    factor B * ((j:ℝ)+2)^4 * (N:ℝ)^4 / (2^j)^2 := by
  have hs : 0 < size L j := by unfold size; positivity
  have hn : 0 < N := lt_of_lt_of_le (by positivity) h1
  have hw : 2^j*(size L j:ℝ) ≤ N := by exact_mod_cast (mulsize hj).le.trans h1
  have hsn : (size L j:ℝ) ≤ N := by
    apply le_trans _ hw; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hl : 0 ≤ Real.log (2*(N:ℝ)/size L j) := by
    apply Real.log_nonneg
    exact (one_le_div (by positivity : 0 < (size L j:ℝ))).mpr (by linarith)
  have hl' : Real.log (2*(N:ℝ)/size L j) ≤ (j:ℝ)+2 := by
    have hn' : (2:ℝ)*N ≤ 2^(j+2)*size L j := by
      have hz : 2*N ≤ 2^(j+2)*size L j := by
        rw [pow_add,mul_comm (2^j:ℕ),mul_assoc,mulsize hj]
        rw [pow_succ] at h2
        omega
      exact_mod_cast hz
    apply (Real.log_le_log (by positivity)
      ((div_le_iff₀ (by positivity : 0 < (size L j:ℝ))).mpr hn')).trans
    rw [Real.log_pow]
    push_cast
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hm : 66000 + 4096*B^2*Real.log (2*(N:ℝ)/size L j)^4 ≤ factor B * ((j:ℝ)+2)^4 := by
    have h4 := pow_le_pow_left₀ hl hl' 4
    have hp : 1 ≤ ((j:ℝ)+2)^4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    unfold factor
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg B)]
  apply (le_div_iff₀ (by positivity : 0 < ((2:ℝ)^j)^2)).mpr
  calc
    _ = (66000 + 4096*B^2*Real.log (2*(N:ℝ)/size L j)^4) * (N:ℝ)^2 *
      (2^j*(size L j:ℝ))^2 := by ring
    _ ≤ factor B * ((j:ℝ)+2)^4 * (N:ℝ)^2 * (N:ℝ)^2 := by
      have := fac B
      gcongr
    _ = _ := by ring

private def tail (j : ℕ) := ((j:ℝ)+2)^12*(1/2:ℝ)^j
private lemma stail : Summable tail := by
  have ht := summable_pow_mul_geometric_of_norm_lt_one 12
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have hh := ((summable_nat_add_iff 2).mpr ht).mul_left 4
  apply hh.congr
  intro j
  unfold tail
  push_cast
  rw [pow_add]; ring

private lemma total (N L : ℕ) (B p : ℝ) (a : ℕ → ℝ)
    (h1 : 2^L ≤ N) (h2 : N < 2^(L+1))
    (hp : 0 < p) (hq : p < 1) (hen : energy N B a) (ha : ∀ i ∈ I N, |a i| ≤ 1) :
    ev p (I N) (fun Y => score N L (delta N p a Y)) ≤
      4*factor B*(N:ℝ)^4 * (∑' j, tail j) := by
  have hfac := fac B
  unfold ev score
  dsimp only
  simp_rw [mul_sum]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (stail.sum_le_tsum (range (L+1)) (fun j _ => by unfold tail; positivity)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ L := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [sum_comm]
  let H := factor B * ((j:ℝ)+2)^4 * (N:ℝ)^4 / ((2:ℝ)^j)^2
  calc
    _ ≤ ∑ _ ∈ slots N L j, ((j:ℝ)+2)^8 * H := by
      apply sum_le_sum
      intro k hk
      have hs : 0 < size L j := by unfold size; positivity
      have hh : size L j ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.sub_le L j)).trans h1
      have ht := (mem_filter.mp hk).2
      have hu := (moment N _ _ B p a hp hq hen ha hs hh ht).trans (scale N L j h1 h2 hj' B)
      apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((j:ℝ)+2)^8))
      unfold ev
      rw [mul_sum]
      apply sum_le_sum; intro Y _
      dsimp only; exact le_of_eq (by ring)
    _ ≤ (4*2^j:ℝ) * (((j:ℝ)+2)^8 * H) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold H; positivity)
      exact_mod_cast (show (slots N L j).card ≤ 4*2^j from
        (card_le_card (filter_subset _ _)).trans (card_range _).le)
    _ = _ := by
      unfold H tail
      rw [div_pow,one_pow]
      field_simp


end
end RandomTriangle

open RandomTriangle Finset Filter in
theorem Conjectures.TriangleLogSaving.Wmc2 : (
open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (a : ℕ → ℝ) (N : ℕ) =>
  (Finset.range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
∀ B u : ℝ, 0 < B → 0 < u → ∀ p : ℝ, 0 < p → p < 1 → ∃ K : ℝ, 0 < K ∧
∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ N ≥ X,
∀ a : ℕ → ℝ, Good a N B → u*N*Real.log N^3 ≤ P a N →
let F := (Finset.Icc 1 N).powerset.filter fun Y =>
 ∀ t ≤ 2*N, |S (fun i => if i ∈ Y then a i else 0) N t-p^2*S a N t| ≤ K*N*Real.sqrt (Real.log N)
1-ε < ∑ Y ∈ F, p^Y.card*(1-p)^(N-Y.card)
) := by
  intro S P D Energy Good B u hB hu p hp hq
  refine ⟨4,by norm_num,?_⟩
  intro ε hε
  let C := 4*factor B*(∑' j, tail j)
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X,hX⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (max 1 (C/ε))))
  refine ⟨max 2 X,?_⟩
  intro N hN a ha _ F
  let L := Nat.log 2 N
  let R := (N:ℝ)*Real.sqrt (Real.log N)
  have hn : 0 < N := by omega
  have h1 : 2^L ≤ N := Nat.pow_log_le_self _ hn.ne'
  have h2 : N < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) N
  have hl := hX N (by omega)
  obtain ⟨hl1,hl2⟩ := max_lt_iff.mp hl
  have hlp : 0 < Real.log N := by linarith
  have hr : 0 < R := by unfold R; positivity
  have hh : ev p (I N) (fun Y => score N L (delta N p a Y)) < ε*R^4 := by
    apply lt_of_le_of_lt (total N L B p a h1 h2 hp hq ha.1 ha.2.1)
    have hb : C < ε*Real.log N^2 := by
      apply lt_of_lt_of_le ((div_lt_iff₀ hε).mp hl2)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hε.le
    calc
      _ = C*(N:ℝ)^4 := by unfold C; ring
      _ < ε*Real.log N^2*(N:ℝ)^4 := mul_lt_mul_of_pos_right hb (by positivity)
      _ = _ := by
        unfold R
        rw [mul_pow, show Real.sqrt (Real.log N)^4 = (Real.sqrt (Real.log N)^2)^2 by ring,
            Real.sq_sqrt hlp.le]
        ring
  classical
  let good := fun Y : Finset ℕ => ∀ t ≤ 2*N,
    |delta N p a Y t| ≤ 4*(N:ℝ)*Real.sqrt (Real.log N)
  let A := (I N).powerset.filter good
  let E := (I N).powerset.filter fun Y => ¬good Y
  have hE : (∑ Y ∈ E, wt p (I N) Y) < ε := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ R^4 by positivity)
    rw [sum_mul]
    apply lt_of_le_of_lt _ hh
    unfold ev
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show E ⊆ (I N).powerset from filter_subset _ _)
      (f := fun Y => wt p (I N) Y * score N L (delta N p a Y))
      (fun Y _ _ => mul_nonneg (wpos hp hq _ _) (score_nn _ _ _)))
    apply sum_le_sum
    intro Y hY
    apply mul_le_mul_of_nonneg_left _ (wpos hp hq _ _)
    by_contra! hmiss
    apply (mem_filter.mp hY).2
    intro t ht'
    have hz : delta N p a Y 0 = 0 := by simp [delta,tri]
    simpa only [R,mul_assoc] using chain N L h2 _ hz R hr hmiss t ht'
  have hsum : (∑ Y ∈ A, wt p (I N) Y) + (∑ Y ∈ E, wt p (I N) Y) = 1 :=
    (sum_filter_add_sum_filter_not _ good (wt p (I N))).trans (wsum _ _)
  have hw : 1-ε < ∑ Y ∈ A, wt p (I N) Y := by linarith
  unfold wt at hw
  rw [cardI] at hw
  exact hw
