import Conjectures.TriangleLogSaving.X10.InterpX

namespace X10
noncomputable section

/-- Finite differences in disjoint pairs of digits, one pair at a time. -/
def mixD : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => mixD n (fun a => f (4*a+1) - f (4*a))

theorem mixD_add (n : ℕ) (f g : ℕ → ℝ) :
    mixD n (fun i => f i + g i) = mixD n f + mixD n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [mixD]
    simp_rw [add_sub_add_comm (f _) (g _)]
    exact ih _ _

theorem mixD_scale (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mixD n (fun i => c * f i) = c * mixD n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [mixD, ← mul_sub]
    exact ih _

theorem mixD_zero (n : ℕ) : mixD n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [mixD, sub_zero] using ih

theorem mixD_abs (n : ℕ) (f : ℕ → ℝ) (e : ℝ)
    (h : ∀ i < 4^n, |f i| ≤ e) : |mixD n f| ≤ 2^n * e := by
  induction n generalizing f e with
  | zero => simpa only [mixD, pow_zero, one_mul] using h 0 (by simp)
  | succ n ih =>
    rw [mixD, pow_succ, mul_assoc]
    apply ih
    intro i hi
    rw [pow_succ] at h
    exact (abs_sub _ _).trans ((add_le_add (h (4*i+1) (by omega))
      (h (4*i) (by omega))).trans_eq (two_mul e).symm)

def clean4 : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, a => a % 4 ≤ 2 ∧ clean4 n (a / 4)

private theorem clean4step {n x c r : ℕ} (hc : (x+c) % 4 ≤ 2)
    (h : clean4 n ((x+c)/4+r)) : clean4 (n+1) (x+(c+4*r)) := by
  rw [clean4]
  constructor
  · omega
  · convert h using 1
    omega

/-- At each position at most two of three possible shifts are forbidden. -/
theorem clean4_anchor (n x y : ℕ) :
    ∃ a < 4^n, ∀ k : ℕ, clean4 n (x+(a+4^n*k)) ∧ clean4 n (y+(a+4^n*k)) := by
  induction n generalizing x y with
  | zero => exact ⟨0, by simp, fun _ => ⟨trivial, trivial⟩⟩
  | succ n ih =>
    have aux : ∃ c : ℕ, c ≤ 2 ∧ (x+c) % 4 ≤ 2 ∧ (y+c) % 4 ≤ 2 := by
      by_cases h0 : x % 4 ≤ 2 ∧ y % 4 ≤ 2
      · exact ⟨0, by decide, h0⟩
      by_cases h1 : (x+1) % 4 ≤ 2 ∧ (y+1) % 4 ≤ 2
      · exact ⟨1, by decide, h1⟩
      exact ⟨2, by decide, by omega⟩
    obtain ⟨c,hc,hx,hy⟩ := aux
    obtain ⟨a,ha,H⟩ := ih ((x+c)/4) ((y+c)/4)
    refine ⟨c+4*a, by rw [pow_succ]; omega, fun k => ?_⟩
    rw [show c+4*a+4^(n+1)*k = c+4*(a+4^n*k) by ring]
    exact ⟨clean4step hx (H k).1, clean4step hy (H k).2⟩

private def strip4 (A : Finset ℕ) : Finset ℕ :=
  (A.filter (fun i => 2 ≤ i)).image (fun i => i-2)

private theorem strip4_le (A : Finset ℕ) : (strip4 A).card ≤ A.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

private theorem strip4_lt (A : Finset ℕ) (h : ∃ i ∈ A, i < 2) :
    (strip4 A).card < A.card := by
  apply lt_of_le_of_lt Finset.card_image_le
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, ?_⟩
  obtain ⟨i,hi,hu⟩ := h
  exact fun hs => (Nat.not_le.mpr hu) (Finset.mem_filter.mp (hs hi)).2

private theorem split4_bit (x a j : ℕ) (hx : x % 4 ≤ 2) (hj : j ≤ 1)
    (A : Finset ℕ) (u : ℕ → Bool) :
    (∀ i ∈ A, (x+(4*a+j)).testBit i = u i) ↔
    (∀ i ∈ A, i < 2 → (x+j).testBit i = u i) ∧
    ∀ i ∈ strip4 A, (x/4+a).testBit i = u (i+2) := by
  have lo (i : ℕ) (hi : i < 2) : (x+(4*a+j)).testBit i = (x+j).testBit i := by
    interval_cases i
    · rw [Nat.testBit_zero, Nat.testBit_zero,
        show (x+(4*a+j)) % 2 = (x+j) % 2 by omega]
    · rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_zero, Nat.testBit_zero,
        show (x+(4*a+j))/2 % 2 = (x+j)/2 % 2 by omega]
  have hi (i : ℕ) : (x+(4*a+j)).testBit (i+2) = (x/4+a).testBit i := by
    rw [← Nat.testBit_div_two_pow]
    congr 1
    norm_num
    omega
  constructor
  · intro h
    constructor
    · intro i hi' hlow
      exact (lo i hlow).symm.trans (h i hi')
    · intro i hi'
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi'
      obtain ⟨hlA,hl2⟩ := Finset.mem_filter.mp hl
      rw [← hi, Nat.sub_add_cancel hl2]
      exact h _ hlA
  · rintro ⟨hl,hu⟩ i hi'
    by_cases hi2 : i < 2
    · exact (lo _ hi2).trans (hl _ hi' hi2)
    have hm : i-2 ∈ strip4 A :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi', by omega⟩, rfl⟩
    have h := hu _ hm
    rw [← hi, Nat.sub_add_cancel (by omega : 2 ≤ i)] at h
    exact h


open scoped Classical

private def lo4 (x y j : ℕ) (A B : Finset ℕ) (u v : ℕ → Bool) : ℝ :=
  if (∀ i ∈ A, i < 2 → (x+j).testBit i = u i) ∧
    (∀ i ∈ B, i < 2 → (y+j).testBit i = v i) then 1 else 0

private theorem split4_cyl (x y a j : ℕ) (hx : x % 4 ≤ 2) (hy : y % 4 ≤ 2) (hj : j ≤ 1)
    (A B : Finset ℕ) (u v : ℕ → Bool) :
    cyl A B u v (x+(4*a+j)) (y+(4*a+j)) = lo4 x y j A B u v *
      cyl (strip4 A) (strip4 B) (fun i => u (i+2)) (fun i => v (i+2)) (x/4+a) (y/4+a) := by
  unfold cyl lo4
  simp only [split4_bit x a j hx hj A u, split4_bit y a j hy hj B v]
  split_ifs <;> norm_num1
  all_goals tauto

theorem mixD_cyl (n x y : ℕ) (hx : clean4 n x) (hy : clean4 n y)
    (A B : Finset ℕ) (u v : ℕ → Bool) (hab : A.card + B.card < n) :
    mixD n (fun i => cyl A B u v (x+i) (y+i)) = 0 := by
  induction n generalizing x y A B u v with
  | zero => omega
  | succ n ih =>
    obtain ⟨hx',hx⟩ := show x % 4 ≤ 2 ∧ clean4 n (x/4) from hx
    obtain ⟨hy',hy⟩ := show y % 4 ≤ 2 ∧ clean4 n (y/4) from hy
    let f := fun i => cyl (strip4 A) (strip4 B) (fun i => u (i+2)) (fun i => v (i+2))
      (x/4+i) (y/4+i)
    let k := lo4 x y 1 A B u v - lo4 x y 0 A B u v
    have eq : (fun i => cyl A B u v (x+(4*i+1)) (y+(4*i+1)) -
          cyl A B u v (x+4*i) (y+4*i)) = fun i => k * f i := by
      funext i
      have he := split4_cyl x y i 0 hx' hy' (by decide) A B u v
      simp only [add_zero] at he
      rw [split4_cyl x y i 1 hx' hy' le_rfl, he]
      exact (sub_mul _ _ _).symm
    rw [mixD, eq, mixD_scale]
    by_cases h : (strip4 A).card + (strip4 B).card < n
    · rw [show mixD n f = 0 from ih _ _ hx hy _ _ _ _ h, mul_zero]
    have hA := strip4_le A
    have hB := strip4_le B
    have hlA : ∀ i ∈ A, ¬i < 2 := fun i hi hlow => by
      have := strip4_lt A ⟨i,hi,hlow⟩
      omega
    have hlB : ∀ i ∈ B, ¬i < 2 := fun i hi hlow => by
      have := strip4_lt B ⟨i,hi,hlow⟩
      omega
    have hk (j : ℕ) : lo4 x y j A B u v = 1 :=
      ite_eq_left ⟨fun i hi hlow => (hlA i hi hlow).elim, fun i hi hlow => (hlB i hi hlow).elim⟩
    dsimp only [k]
    rw [hk, hk, sub_self, zero_mul]

theorem mixD_W (d x y : ℕ) (hx : clean4 (d+1) x) (hy : clean4 (d+1) y)
    (w : ℕ → ℕ → ℝ) (hw : w ∈ W d) :
    mixD (d+1) (fun i => w (x+i) (y+i)) = 0 := by
  unfold W at hw
  induction hw using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨A,B,hab,u,v,rfl⟩ := hf
    exact mixD_cyl _ _ _ hx hy A B u v (by omega)
  | zero => exact mixD_zero _
  | add f g _ _ ihf ihg =>
    simp only [Pi.add_apply, mixD_add, ihf, ihg, add_zero]
  | smul c f _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, mixD_scale, ih, mul_zero]

end
end X10


namespace X10
noncomputable section
open Finset Polynomial

def gdX : ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, f, a => f a
  | n+1, R, f, a => gdX n R f (a+R) - gdX n R f a

theorem gdX_sub (n R : ℕ) (f g : ℕ → ℝ) (a : ℕ) :
    gdX n R (fun x => f x - g x) a = gdX n R f a - gdX n R g a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [gdX, gdX, gdX, ih, ih]; ring

theorem gdX_comm (n R h : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    gdX n R (fun x => f (x+h) - f x) a = gdX n R f (a+h) - gdX n R f a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [gdX, ih, ih, gdX, gdX, show a+R+h = a+h+R by omega]
    ring

private theorem gd_tel (f : ℕ → ℝ) (a h k : ℕ) (B : ℝ)
    (hb : ∀ i < k, |f (a+i*h+h) - f (a+i*h)| ≤ B) :
    |f (a+k*h) - f a| ≤ k * B := by
  have eq := sum_range_sub (fun i => f (a+i*h)) k
  simp only [add_mul, one_mul, zero_mul, add_zero, ← add_assoc] at eq
  rw [← eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := range k)
    (f := fun i => |f (a+i*h+h) - f (a+i*h)|) (g := fun _ => B)
    (fun i hi => hb i (mem_range.mp hi)))

/-- Replacing each small step by a common multiple costs at most that multiple. -/
theorem gdX_of_mix (n R h : ℕ) (f : ℕ → ℝ) (a : ℕ) (B : ℝ)
    (hh : 0 < h) (hr : h*4^n ∣ R) (hB : 0 ≤ B)
    (hb : ∀ x : ℕ, a ≤ x → x ≤ a+n*R →
      |mixD n (fun i => f (x+h*i))| ≤ B) :
    |gdX n R f a| ≤ (R:ℝ)^n * B := by
  induction n generalizing h f a with
  | zero =>
    simpa only [gdX, mixD, pow_zero, one_mul, mul_zero, add_zero] using
      hb a le_rfl (by omega)
  | succ n ih =>
    have h4 : h*4*4^n ∣ R := by rw [mul_assoc, ← pow_succ']; exact hr
    have hdiv : h ∣ R := dvd_trans (dvd_mul_right _ _) hr
    obtain ⟨k,hk⟩ := hdiv
    have hkr : k*h = R := (Nat.mul_comm _ _).trans hk.symm
    have hkle : k ≤ R := by
      calc
        k = k*1 := (mul_one _).symm
        _ ≤ k*h := Nat.mul_le_mul_left _ hh
        _ = R := hkr
    have step (i : ℕ) (hi : i < k) :
        |gdX n R f (a+i*h+h) - gdX n R f (a+i*h)| ≤ (R:ℝ)^n * B := by
      rw [← gdX_comm]
      refine ih (h*4) (fun x => f (x+h) - f x) (a+i*h) (by omega) h4 ?_
      intro x hx1 hx2
      have hir : i*h ≤ R := (Nat.mul_le_mul_right h hi.le).trans_eq hkr
      have hx := hb x (by omega) (by rw [Nat.succ_mul]; omega)
      rw [mixD] at hx
      simpa only [mul_add, mul_one, ← mul_assoc, ← add_assoc] using hx
    have hh' := gd_tel (gdX n R f) a h k ((R:ℝ)^n * B) step
    rw [hkr] at hh'
    rw [gdX, pow_succ', mul_assoc]
    exact hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkle) (by positivity))

/-- The initial block of zeros makes repeated summation well conditioned. -/
theorem gdX_recover (n R L : ℕ) (f : ℕ → ℝ) (a k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hk : k ≤ L) (h0 : ∀ i < n, f (a+i*R) = 0)
    (hb : ∀ i ≤ k, |gdX n R f (a+i*R)| ≤ B) :
    |f (a+k*R)| ≤ (L:ℝ)^n * B := by
  induction n generalizing f k with
  | zero => simpa only [gdX, pow_zero, one_mul] using hb k le_rfl
  | succ n ih =>
    let g := fun x => f (x+R) - f x
    have h0g (i : ℕ) (hi : i < n) : g (a+i*R) = 0 := by
      dsimp [g]
      rw [show a+i*R+R = a+(i+1)*R by ring, h0 (i+1) (by omega), h0 i (by omega), sub_zero]
    have hbg (i : ℕ) (hi : i ≤ k) : |gdX n R g (a+i*R)| ≤ B := by
      dsimp only [g]
      rw [gdX_comm]
      exact hb _ hi
    have step (i : ℕ) (hi : i < k) : |f (a+i*R+R) - f (a+i*R)| ≤ (L:ℝ)^n * B :=
      ih g i (by omega) h0g (fun j hj => hbg j (by omega))
    have h := gd_tel f a R k ((L:ℝ)^n * B) step
    have hf : f a = 0 := by simpa using h0 0 (Nat.succ_pos _)
    rw [hf, sub_zero] at h
    rw [pow_succ', mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))

end
end X10


namespace X10
noncomputable section
open Finset Polynomial

def polyMixX : ℕ → ℕ → ℝ[X] → ℝ[X]
  | 0, _, p => p
  | n+1, h, p => polyMixX n (h*4) (p.comp (X+C (h:ℝ)) - p)

theorem polyMixX_degree (n h : ℕ) (p : ℝ[X]) :
    (polyMixX n h p).natDegree ≤ p.natDegree := by
  induction n generalizing h p with
  | zero => exact le_rfl
  | succ n ih =>
    rw [polyMixX]
    refine (ih _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ le_rfl))
    exact natDegree_comp_le.trans (by rw [natDegree_X_add_C, mul_one])

theorem polyMixX_eval (n h a : ℕ) (p : ℝ[X]) :
    (polyMixX n h p).eval (a:ℝ) = mixD n (fun i => p.eval ((a+h*i:ℕ):ℝ)) := by
  induction n generalizing h p with
  | zero => simp [polyMixX, mixD]
  | succ n ih =>
    rw [polyMixX, ih, mixD]
    congr 1
    funext i
    simp only [eval_sub, eval_comp, eval_add, eval_X, eval_C, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring_nf

private theorem gdX_poly (n R a : ℕ) (p : ℝ[X]) :
    gdX n R (fun i => p.eval (i:ℝ)) a =
    (fwdDiff (1:ℝ))^[n] (fun z => p.eval (a+R*z)) 0 := by
  have aux (j : ℕ) :
      gdX n R (fun i => p.eval (i:ℝ)) (a+j*R) =
      (fwdDiff (1:ℝ))^[n] (fun z => p.eval (a+R*z)) (j:ℝ) := by
    induction n generalizing j with
    | zero => simp [gdX, mul_comm]
    | succ n ih =>
      rw [gdX, show a+j*R+R = a+(j+1)*R by ring, ih, ih,
        Function.iterate_succ_apply']
      simp only [fwdDiff, Nat.cast_add, Nat.cast_one]
  simpa using aux 0

theorem gdX_low (n R a : ℕ) (p : ℝ[X]) (hp : p.natDegree < n) :
    gdX n R (fun i => p.eval (i:ℝ)) a = 0 := by
  let v : ℝ[X] := C (a:ℝ) + C (R:ℝ) * X
  have hv : v.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hpv : (p.comp v).natDegree < n :=
    lt_of_le_of_lt (natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hv).trans_eq (mul_one _))) hp
  rw [gdX_poly]
  have he : (fun z : ℝ => p.eval (a+R*z)) = fun z : ℝ => (p.comp v).eval z := by
    ext z
    simp [v]
  rw [he, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hpv]
  rfl

private theorem interp_auxX (d : ℕ) (v u : ℕ → ℝ)
    (h : Set.InjOn v ↑(range (d+1))) :
    ∃ s : ℝ[X], s.natDegree ≤ d ∧ ∀ i < d+1, s.eval (v i) = u i := by
  refine ⟨(Lagrange.interpolate (range (d+1)) v) u, ?_, ?_⟩
  · have hle := Lagrange.degree_interpolate_lt u h
    rw [Finset.card_range] at hle
    by_cases hs : (Lagrange.interpolate (range (d+1)) v) u = 0
    · rw [hs, natDegree_zero]
      exact Nat.zero_le _
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hs).mpr hle)
  · intro i hi
    exact Lagrange.eval_interpolate_at_node u h (mem_range.mpr hi)

theorem interp_gridX (d a R : ℕ) (hR : 0 < R) (p : ℝ[X]) :
    ∃ s : ℝ[X], s.natDegree ≤ d ∧
      ∀ i < d+1, s.eval ((a+i*R:ℕ):ℝ) = p.eval ((a+i*R:ℕ):ℝ) := by
  let v : ℕ → ℝ := fun i => ((a+i*R:ℕ):ℝ)
  have h : Set.InjOn v ↑(range (d+1)) := by
    intro i _ j _ hij
    have e : a+i*R = a+j*R := by exact_mod_cast (show ((a+i*R:ℕ):ℝ) = ((a+j*R:ℕ):ℝ) from hij)
    exact Nat.eq_of_mul_eq_mul_right hR (Nat.add_left_cancel e)
  exact interp_auxX d v (fun i => p.eval (v i)) h

end
end X10


namespace X10
noncomputable section
open Polynomial

def MidRuleX : Prop :=
  ∀ (q : ℕ) (p : ℝ[X]), p.natDegree ≤ q → ∀ x H B y : ℝ, 0 < H → 0 ≤ B →
    (∀ i : ℕ, i ≤ q → |p.eval (x+(i:ℝ)*H)| ≤ B ∧ |p.eval (x-(i:ℝ)*H)| ≤ B) →
    |y-x| ≤ H → |p.eval y| ≤ 96*(2*(q:ℝ)+1)*B


theorem mid_gridX (hmid : MidRuleX) (q R o x : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ q)
    (B : ℝ) (hB : 0 ≤ B) (hr : 0 < R) (hx : o+q*R ≤ x)
    (h : ∀ k : ℕ, o+k*R ≤ x+q*R → x ≤ o+k*R+(q+1)*R →
        |p.eval ((o+k*R:ℕ):ℝ)| ≤ B) :
    |p.eval (x:ℝ)| ≤ 96*(2*(q:ℝ)+1)*B := by
  let j := (x-o)/R
  have hle : o+j*R ≤ x := by
    have := Nat.div_mul_le_self (x-o) R
    dsimp [j]
    omega
  have hun : x < o+j*R+R := by
    have ha := Nat.mod_add_div (x-o) R
    rw [mul_comm R] at ha
    have := Nat.mod_lt (x-o) hr
    dsimp [j]
    omega
  have hqj : q ≤ j := by
    dsimp only [j]
    exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
  refine hmid q p hp ((o+j*R:ℕ):ℝ) R B x (by positivity) hB ?_ ?_
  · intro i hi
    have hiR := Nat.mul_le_mul_right R hi
    constructor
    · have ht := h (j+i) (by rw [add_mul]; omega) (by rw [add_mul, add_mul]; omega)
      rw [show ((o+(j+i)*R:ℕ):ℝ) = ((o+j*R:ℕ):ℝ)+i*(R:ℝ) by push_cast; ring] at ht
      exact ht
    · have hij := hi.trans hqj
      have ht := h (j-i) (by rw [Nat.sub_mul]; omega)
        (by rw [Nat.sub_mul, add_mul, one_mul]; omega)
      have he : ((o+(j-i)*R:ℕ):ℝ) = ((o+j*R:ℕ):ℝ)-i*(R:ℝ) := by
        push_cast [Nat.cast_sub hij]
        ring
      rw [he] at ht
      exact ht
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)), sub_le_iff_le_add]
    exact_mod_cast (show x ≤ R+(o+j*R) by omega)

end
end X10


namespace X10
noncomputable section
open Polynomial

private theorem mixErrX (d L a c x : ℕ)
    (ha : clean4 (d+1) (a+x)) (hc : clean4 (d+1) (c+x))
    (ya : x+a+4^(d+1) ≤ L) (yc : x+c+4^(d+1) ≤ L)
    (p : ℝ[X]) (w : ℕ → ℕ → ℝ) (hw : w ∈ W d) (ε : ℝ)
    (hb : ∀ v : ℕ, v+a < L → v+c < L → |p.eval (v:ℝ) + w (v+a) (v+c)| ≤ ε) :
    |(polyMixX (d+1) 1 p).eval (x:ℝ)| ≤ 2^(d+1) * ε := by
  have he := mixD_abs (d+1) (fun i => p.eval ((x+i:ℕ):ℝ) + w (a+x+i) (c+x+i)) ε
    (fun i hi => by
      rw [show a+x+i = x+i+a by omega, show c+x+i = x+i+c by omega]
      exact hb _ (by omega) (by omega))
  rw [mixD_add, mixD_W _ _ _ ha hc _ hw, add_zero] at he
  rw [polyMixX_eval]
  simpa only [one_mul] using he

theorem gridMixX (hmid : MidRuleX) (d q L a c R : ℕ)
    (hR : (q+(d+1)+4)*R ≤ L/32) (hr : R = 4^(d+1))
    (p : ℝ[X]) (hp : p.natDegree ≤ q) (w : ℕ → ℕ → ℝ) (hw : w ∈ W d)
    (ε : ℝ) (he : 0 ≤ ε)
    (hb : ∀ v : ℕ, v+a < L → v+c < L → |p.eval (v:ℝ) + w (v+a) (v+c)| ≤ ε)
    (x : ℕ) (hx : L/32 ≤ x) (ha : x+a+L/32 < L) (hc : x+c+L/32 < L) :
    |mixD (d+1) (fun i => p.eval ((x+1*i:ℕ):ℝ))| ≤
      96*(2*(q:ℝ)+1)*(2^(d+1)*ε) := by
  obtain ⟨o,ho,ho'⟩ := clean4_anchor (d+1) a c
  rw [← hr] at ho ho'
  rw [add_mul, add_mul] at hR
  have hpos : 0 < R := by rw [hr]; positivity
  rw [← polyMixX_eval]
  refine mid_gridX hmid q R o x _ ((polyMixX_degree _ _ _).trans hp) _
    (by positivity) hpos (by omega) ?_
  intro k hk _
  rw [mul_comm k R] at hk ⊢
  exact mixErrX d L a c _ (ho' k).1 (ho' k).2
    (by rw [← hr]; omega) (by rw [← hr]; omega) p w hw ε hb

theorem gridDiffX (hmid : MidRuleX) (d q L a c R : ℕ)
    (hR : (q+(d+1)+4)*R ≤ L/32) (hr : R = 4^(d+1))
    (p : ℝ[X]) (hp : p.natDegree ≤ q) (w : ℕ → ℕ → ℝ) (hw : w ∈ W d)
    (ε : ℝ) (he : 0 ≤ ε)
    (hb : ∀ v : ℕ, v+a < L → v+c < L → |p.eval (v:ℝ) + w (v+a) (v+c)| ≤ ε)
    (x : ℕ) (hx : L/16 ≤ x) (ha : x+a+L/16 < L) (hc : x+c+L/16 < L) :
    |gdX (d+1) R (fun i => p.eval (i:ℝ)) x| ≤
      (R:ℝ)^(d+1) * (96*(2*(q:ℝ)+1)*(2^(d+1)*ε)) := by
  refine gdX_of_mix (d+1) R 1 _ x _ (by decide) (by rw [one_mul, hr]) (by positivity) ?_
  intro y hy hy'
  apply gridMixX hmid d q L a c R hR hr p hp w hw ε he hb y
  · omega
  · rw [add_mul, add_mul] at hR
    omega
  · rw [add_mul, add_mul] at hR
    omega

end
end X10


namespace X10
noncomputable section
open Polynomial

private theorem recoverGridX (hmid : MidRuleX) (d q L a c R : ℕ)
    (hR : (q+(d+1)+4)*R ≤ L/32) (hr : R = 4^(d+1))
    (p : ℝ[X]) (hp : p.natDegree ≤ q) (w : ℕ → ℕ → ℝ) (hw : w ∈ W d)
    (ε : ℝ) (he : 0 ≤ ε)
    (hb : ∀ v : ℕ, v+a < L → v+c < L → |p.eval (v:ℝ) + w (v+a) (v+c)| ≤ ε)
    (s : ℝ[X]) (hs : s.natDegree ≤ d)
    (hs0 : ∀ i < d+1, s.eval ((L/16+i*R:ℕ):ℝ) = p.eval ((L/16+i*R:ℕ):ℝ))
    (k : ℕ) (ha : L/16+k*R+a+L/16 < L) (hc : L/16+k*R+c+L/16 < L) :
    |(p-s).eval ((L/16+k*R:ℕ):ℝ)| ≤
      (L:ℝ)^(d+1)*((R:ℝ)^(d+1) * (96*(2*(q:ℝ)+1)*(2^(d+1)*ε))) := by
  have hrp : 0 < R := by rw [hr]; positivity
  have hk : k ≤ L := by
    have hkR : k ≤ k*R := by simpa using Nat.mul_le_mul_left k hrp
    omega
  rw [eval_sub]
  refine gdX_recover (d+1) R L (fun i => p.eval (i:ℝ) - s.eval (i:ℝ)) (L/16) k _
    (by positivity) hk ?_ ?_
  · intro i hi
    rw [hs0 i hi, sub_self]
  · intro i hi
    rw [gdX_sub, gdX_low _ _ _ s (Nat.lt_succ_of_le hs), sub_zero]
    have hle := Nat.mul_le_mul_right R hi
    exact gridDiffX hmid d q L a c R hR hr p hp w hw ε he hb _
      (by omega) (by omega) (by omega)

theorem anchorRuleX (hmid : MidRuleX) (d q L a c : ℕ) (_hL : 32 ∣ L) (_ha : a ≤ L/2) (_hc : c ≤ L/2)
    (hq : d+1 ≤ q) (hR : (q+(d+1)+4)*4^(d+1) ≤ L/32)
    (p : ℝ[X]) (hp : p.natDegree ≤ q) (w : ℕ → ℕ → ℝ) (hw : w ∈ W d)
    (ε : ℝ) (he : 0 ≤ ε)
    (hb : ∀ v : ℕ, v+a < L → v+c < L → |p.eval (v:ℝ) + w (v+a) (v+c)| ≤ ε) :
    ∃ s : ℝ[X], s.natDegree ≤ d ∧
      ∀ v : ℕ, L/8 ≤ v → v+a+L/8 < L → v+c+L/8 < L →
        |p.eval (v:ℝ) - s.eval (v:ℝ)| ≤
          ((L:ℝ)*4^(d+1))^(d+1) * (96*(2*(q:ℝ)+1))^2 * 2^(d+1) * ε := by
  let R := 4^(d+1)
  have hr : 0 < R := by dsimp [R]; positivity
  obtain ⟨s,hs,hs0⟩ := interp_gridX d (L/16) R hr p
  have hp' : (p-s).natDegree ≤ q := (natDegree_sub_le _ _).trans (max_le hp (by omega))
  refine ⟨s, hs, ?_⟩
  intro v hv ha hc
  have hm := mid_gridX hmid q R (L/16) v (p-s) hp'
    ((L:ℝ)^(d+1)*((R:ℝ)^(d+1) * (96*(2*(q:ℝ)+1)*(2^(d+1)*ε))))
    (by positivity) hr
  have hh : (q+(d+1)+4)*R ≤ L/32 := hR
  rw [add_mul, add_mul] at hh
  specialize hm (by omega)
  have hh' := hm (fun k hk _ =>
    recoverGridX hmid d q L a c R hR rfl p hp w hw ε he hb s hs hs0 k
      (by omega) (by omega))
  rw [eval_sub] at hh'
  refine hh'.trans_eq ?_
  dsimp only [R]
  push_cast
  rw [mul_pow]
  ring

end
end X10

namespace X10
noncomputable section
open Polynomial

theorem anchor (d q L a c : ℕ) (hL : 32 ∣ L) (ha : a ≤ L/2) (hc : c ≤ L/2)
    (hq : d+1 ≤ q) (hR : (q+(d+1)+4)*4^(d+1) ≤ L/32)
    (p : ℝ[X]) (hp : p.natDegree ≤ q) (w : ℕ → ℕ → ℝ) (hw : w ∈ W d)
    (ε : ℝ) (he : 0 ≤ ε)
    (hb : ∀ v : ℕ, v+a < L → v+c < L → |p.eval (v:ℝ) + w (v+a) (v+c)| ≤ ε) :
    ∃ s : ℝ[X], s.natDegree ≤ d ∧
      ∀ v : ℕ, L/8 ≤ v → v+a+L/8 < L → v+c+L/8 < L →
        |p.eval (v:ℝ) - s.eval (v:ℝ)| ≤
          ((L:ℝ)*4^(d+1))^(d+1) * (96*(2*(q:ℝ)+1))^2 * 2^(d+1) * ε := by
  exact anchorRuleX central d q L a c hL ha hc hq hR p hp w hw ε he hb

end
end X10
