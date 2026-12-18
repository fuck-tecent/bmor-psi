import Conjectures.Cuts.Refute5be6ac18a249c484d791ea11.Part1


/- ### A product approximation using frequencies from heavy bins

Set the oscillatory part of each light frequency to zero, keeping the
probability vector unchanged. The local squared error estimate and the norm
lower bound control this change. The product estimate then selects L³ samples.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

def atom (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (s x : ZMod m) : ℝ :=
  if Heavy q η p s then (ZMod.stdAddChar (s*x)).re else 0

def reduced (q L : ℕ) (η : ℝ) (ψ p : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  ψ x * factor L (∑ s, p s * atom q η p s x)^(L^3)

lemma atom_bound (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (s x : ZMod m) :
    |atom q η p s x| ≤ 1 := by
  unfold atom
  split
  · exact (Complex.abs_re_le_norm _).trans (char_norm _).le
  · simp

lemma atom_eq (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (x : ZMod m) :
    Wave p x - (∑ s, p s * atom q η p s x) = Wave (light q η p) x := by
  unfold Wave
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  unfold light atom
  split <;> simp

lemma factor_pow_lipschitz {L : ℕ} (hL : 2 ≤ L) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |factor L a^(L^3) - factor L b^(L^3)| ≤ |a-b| * ((L^3:ℕ):ℝ) := by
  obtain ⟨ha',ha''⟩ := factor_bounds hL ha
  obtain ⟨hb',hb''⟩ := factor_bounds hL hb
  have hmax : max |factor L a| |factor L b| ≤ 1 := max_le
    (by rw [abs_of_nonneg (by linarith)]; exact ha'')
    (by rw [abs_of_nonneg (by linarith)]; exact hb'')
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hmax)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [show factor L a - factor L b = (a-b)/((L:ℝ)^2+1) by unfold factor; ring,
    abs_div, abs_of_pos (show 0 < (L:ℝ)^2+1 by positivity)]
  exact div_le_self (abs_nonneg _) (by linarith [sq_nonneg (L:ℝ)])

def errorSq (u v : ZMod m → ℝ) : ℝ :=
  ∑ x, (u x - v x)^2

lemma error_triangle (u v z : ZMod m → ℝ) :
    errorSq u z ≤ 2*errorSq u v + 2*errorSq v z := by
  unfold errorSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by linarith [sq_nonneg (u x - 2*v x + z x)]

lemma sqTotal_le (u v : ZMod m → ℝ) :
    SqTotal v ≤ 2*SqTotal u + 2*errorSq u v := by
  unfold SqTotal errorSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by linarith [sq_nonneg (2*u x - v x)]

lemma error_reduced {N q L : ℕ} (hL : 2 ≤ L) (η : ℝ) (ψ p : ZMod m → ℝ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1) (hz : ∀ x, ¬ Near N x → ψ x = 0)
    (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) :
    errorSq (Weight L ψ p) (reduced q L η ψ p) ≤
      (∑ x : ZMod m, if Near N x then Wave (light q η p) x ^ 2 else 0) *
      (((L^3:ℕ):ℝ))^2 := by
  rw [sum_mul]
  unfold errorSq
  refine sum_le_sum fun x _ => ?_
  by_cases hx : Near N x
  · rw [ite_eq_left hx, ← sq_abs (Wave (light q η p) x), ← mul_pow,
       ← sq_abs (Weight L ψ p x - _)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    change |ψ x * factor L (Wave p x)^(L^3) -
      ψ x * factor L (∑ s, p s * atom q η p s x)^(L^3)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hψ0 x), ← atom_eq]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hψ1 x)).trans ?_
    apply factor_pow_lipschitz hL (wave_abs p hp hP x)
    exact weighted_abs p _ hp hP (fun i => atom_bound _ _ _ _ _)
  · simp [hz x hx, hx, Weight, reduced]

lemma reduced_small {L : ℕ} (hL : 2 ≤ L) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m N q : ℕ) [NeZero m], m = q*N → N ≤ m →
      ∀ ψ p : ZMod m → ℝ, (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
      (∀ x, Near (N/4) x → ψ x = 1) → (∀ x, ¬ Near N x → ψ x = 0) →
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      errorSq (Weight L ψ p) (reduced q L η ψ p) ≤ ε * SqTotal (Weight L ψ p) := by
  let n := L^3
  have hn : 0 < (n:ℝ) := by
    unfold n
    have : 0 < L := by omega
    positivity
  let ξ := ε * (1/4:ℝ)^n / (4*(n:ℝ)^2)
  obtain ⟨η,hη,h⟩ := light_small (ξ:=ξ) (by dsimp [ξ]; positivity)
  refine ⟨η,hη, ?_⟩
  intro m N q inst hm hNm ψ p hψ0 hψ1 hψe hz hp hP
  refine (error_reduced hL η ψ p hψ0 hψ1 hz hp hP).trans ?_
  refine (mul_le_mul_of_nonneg_right (h m N q hm p hp hP) (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_lower hL hNm ψ p hψe hp hP) he.le)
  change (N:ℝ) * ξ * (n:ℝ)^2 ≤ ε * ((1/4:ℝ)^n * ((N:ℝ)/4))
  unfold ξ
  field_simp
  exact le_rfl

def sampleFn {n : ℕ} (q L : ℕ) (η : ℝ) (ψ p : ZMod m → ℝ) (σ : Fin n → ZMod m)
    (x : ZMod m) : ℝ :=
  ψ x * ∏ i, factor L (atom q η p (σ i) x)

lemma product_sample {L : ℕ} (hL : 8 ≤ L) {ε : ℝ} (he : 0 < ε)
    (he1 : ε ≤ 1) (heL : 8 ≤ ε * L) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m N q : ℕ) [NeZero m], m = q*N → N ≤ m →
      ∀ ψ p : ZMod m → ℝ, (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
      (∀ x, Near (N/4) x → ψ x = 1) → (∀ x, ¬ Near N x → ψ x = 0) →
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      ∃ σ : Fin (L^3) → ZMod m, errorSq (Weight L ψ p) (sampleFn q L η ψ p σ) ≤
        10 * ε * SqTotal (Weight L ψ p) := by
  obtain ⟨η,hη,h⟩ := reduced_small (by omega : 2 ≤ L) he
  refine ⟨η,hη, ?_⟩
  intro m N q inst hm hNm ψ p hψ0 hψ1 hψe hz hp hP
  let v := reduced q L η ψ p
  let w := Weight L ψ p
  have hv : errorSq w v ≤ ε * SqTotal w := h m N q hm hNm ψ p hψ0 hψ1 hψe hz hp hP
  have hv' : SqTotal v ≤ 4 * SqTotal w := by
    have hw : 0 ≤ SqTotal w := sum_nonneg fun x _ => sq_nonneg _
    linarith [sqTotal_le w v, mul_le_of_le_one_left hw he1]
  obtain ⟨σ,hσ⟩ := sample_factor hL heL p (atom q η p) ψ hp hP (atom_bound _ _ _)
  change errorSq v (sampleFn q L η ψ p σ) ≤ ε * SqTotal v at hσ
  refine ⟨σ, (error_triangle w v (sampleFn q L η ψ p σ)).trans ?_⟩
  change 2*errorSq w v + 2*errorSq v (sampleFn q L η ψ p σ) ≤ 10*ε * SqTotal w
  linarith [mul_le_mul_of_nonneg_left hv' he.le]

end GreenNeg.Mass
end

/- ### Concentration near short sums of the sampled frequencies

Each factor mixes three translates of the preceding Fourier transform
with nonnegative coefficients of sum at most one. Convexity bounds the
squared norm outside the enlarged set by the preceding tail. Iterating and
applying Parseval to the approximation error gives the desired concentration.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Mass

variable {m : ℕ} [NeZero m]

def centre (q : ℕ) (η : ℝ) (p : ZMod m → ℝ) (s : ZMod m) : ZMod m :=
  if Heavy q η p s then s else 0

/-- Multiplication by a linear factor only moves Fourier mass by the
    corresponding frequency (or its negative). -/
lemma ft_atom (f p : ZMod m → ℝ) (s t : ZMod m) (q L : ℕ) (η : ℝ)
    (a b : ℝ)
    (ha : a = 1 - 1 / ((L:ℝ)^2+1)) (hb : b = 1 / (2 * ((L:ℝ)^2+1))) :
    rawFT (fun x => f x * factor L (atom q η p s x)) t =
      (a:ℂ)*rawFT f t + if Heavy q η p s then
         (b:ℂ)*rawFT f (t+s) + (b:ℂ)*rawFT f (t+ -s) else 0 := by
  by_cases hs : Heavy q η p s
  · rw [ite_eq_left hs]
    unfold rawFT FT
    simp only [← mul_div_assoc, ← add_div]
    congr 1
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [ha, hb, atom, hs, ite_true, factor, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.re_eq_add_conj, char_conj, add_mul, neg_mul, AddChar.map_add_eq_mul]
    ring
  · rw [ite_eq_right hs, add_zero]
    unfold rawFT FT
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [atom, hs, ite_false, factor, sub_zero, ← ha, Complex.ofReal_mul]
    ring

lemma convex_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b+b=1)
    {X Y Z V : ℝ} (hX : 0 ≤ X) (h : X ≤ a*Y + (b*Z + b*V)) :
    X^2 ≤ a*Y^2 + (b*Z^2 + b*V^2) := by
  have hY := mul_nonneg ha (sq_nonneg (X-Y))
  have hZ := mul_nonneg hb (sq_nonneg (X-Z))
  have hV := mul_nonneg hb (sq_nonneg (X-V))
  have hq := mul_le_mul_of_nonneg_left h hX
  have hs : (a+b+b)*X^2 = X^2 := by rw [ht, one_mul]
  linarith

lemma ft_atom_sq (f p : ZMod m → ℝ) (s t : ZMod m) (q L : ℕ) (η : ℝ)
    (a b : ℝ)
    (ha : a = 1 - 1 / ((L:ℝ)^2+1)) (hb : b = 1 / (2 * ((L:ℝ)^2+1)))
    (u : ZMod m) (hu : u = centre q η p s) :
    ‖rawFT (fun x => f x * factor L (atom q η p s x)) t‖^2 ≤
      a*‖rawFT f t‖^2 + (b*‖rawFT f (t+u)‖^2 + b*‖rawFT f (t+ -u)‖^2) := by
  have ha0 : 0 ≤ a := by
    rw [ha, sub_nonneg, div_le_one (by positivity)]
    linarith [sq_nonneg (L:ℝ)]
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have ht : a+b+b=1 := by rw [ha,hb]; field_simp; ring
  refine convex_sq ha0 hb0 ht (norm_nonneg _) ?_
  rw [ft_atom f p s t q L η a b ha hb]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
  · by_cases hs : Heavy q η p s
    · rw [ite_eq_left hs, hu, centre, ite_eq_left hs]
      refine norm_add_le_of_le ?_ ?_ <;>
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
    · rw [ite_eq_right hs, norm_zero]
      positivity

lemma tail_atom (f p : ZMod m → ℝ) (s : ZMod m) (q L : ℕ) (η : ℝ)
    (u : ZMod m) (hu : u = centre q η p s) (C C' : ZMod m → Prop)
    (hC : ∀ t, ¬ C' t → ¬ C t ∧ ¬ C (t+u) ∧ ¬ C (t+ -u)) :
    tail (fun x => f x * factor L (atom q η p s x)) C' ≤ tail f C := by
  let a := 1 - 1 / ((L:ℝ)^2+1)
  let b := 1 / (2 * ((L:ℝ)^2+1))
  let V (t : ZMod m) := if C t then 0 else ‖rawFT f t‖^2
  have hV (t : ZMod m) : 0 ≤ V t := by unfold V; split <;> positivity
  have ha : 0 ≤ a := by
    dsimp [a]
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith [sq_nonneg (L:ℝ)]
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ht : a+b+b=1 := by dsimp [a,b]; field_simp; ring
  have hsum (v : ZMod m) : (∑ t, V (t+v)) = ∑ t, V t :=
    Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ => rfl
  calc
    _ ≤ ∑ t, (a*V t + (b*V (t+u) + b*V (t+ -u))) := by
      unfold tail
      refine sum_le_sum fun t _ => ?_
      by_cases h : C' t
      · rw [ite_eq_left h]
        exact add_nonneg (mul_nonneg ha (hV _))
          (add_nonneg (mul_nonneg hb (hV _)) (mul_nonneg hb (hV _)))
      · obtain ⟨h0,h1,h2⟩ := hC t h
        simp only [V, ite_eq_right h, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
        exact ft_atom_sq f p s t q L η a b rfl rfl u hu
    _ = tail f C := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
          ← mul_sum, hsum u, hsum (-u), ← add_mul, ← add_mul, ← add_assoc, ht, one_mul]
      rfl

def reachable {n : ℕ} (q R : ℕ) (u : Fin n → ZMod m) (I : Finset (Fin n))
    (t : ZMod m) : Prop :=
  ∃ k : Fin n → ℤ, (∀ i, (k i).natAbs ≤ R) ∧
    ∃ z : ℤ, z.natAbs ≤ q*R ∧ t = (∑ i ∈ I, (k i) • u i) + (z:ZMod m)

omit [NeZero m] in
lemma reach_step {n q R : ℕ} {u : Fin n → ZMod m} {I : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ I) {t : ZMod m} (ht : reachable q R u I t)
    (z : ℤ) (hz : z.natAbs ≤ R) :
    reachable q R u (insert i I) (t+z • u i) := by
  obtain ⟨k,hk,v,hv,he⟩ := ht
  refine ⟨Function.update k i z, ?_, v, hv, ?_⟩
  · intro j
    by_cases h : j=i
    · simp [h, hz]
    · simp [Function.update_of_ne h, hk]
  · have hs : ∑ j ∈ I, Function.update k i z j • u j =
        ∑ j ∈ I, k j • u j := by
      refine sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; contradiction
      rw [Function.update_of_ne hji]
    rw [sum_insert hi, Function.update_self, hs, he]
    abel

omit [NeZero m] in
lemma reach_insert {n q R : ℕ} {u : Fin n → ZMod m} {I : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ I) (hR : 1 ≤ R) (t : ZMod m)
    (ht : ¬reachable q R u (insert i I) t) :
    ¬reachable q R u I t ∧ ¬reachable q R u I (t+u i) ∧
      ¬reachable q R u I (t+ -u i) := by
  refine ⟨fun h => ht ?_, fun h => ht ?_, fun h => ht ?_⟩
  · simpa using reach_step hi h 0 (by simp)
  · simpa using reach_step hi h (-1) (by simpa using hR)
  · simpa using reach_step hi h 1 (by simpa using hR)

lemma tail_product {n : ℕ} (σ : Fin n → ZMod m) (q L R : ℕ) (hR : 1 ≤ R)
    (η : ℝ) (ψ p : ZMod m → ℝ) :
    tail (sampleFn q L η ψ p σ)
      (Short q R (fun i => centre q η p (σ i))) ≤ tail ψ (Near (q*R)) := by
  let u := fun i => centre q η p (σ i)
  let f := fun (I : Finset (Fin n)) x => ψ x * ∏ i ∈ I, factor L (atom q η p (σ i) x)
  have aux (I : Finset (Fin n)) :
      tail (f I) (reachable q R u I) ≤ tail ψ (Near (q*R)) := by
    induction I using Finset.induction_on with
    | empty =>
      have he : reachable q R u ∅ = Near (q*R) := by
        funext t
        apply propext
        constructor
        · rintro ⟨_,_,z,hz,ht⟩
          exact ⟨z,hz, by simpa using ht⟩
        · rintro ⟨z,hz,ht⟩
          exact ⟨fun _ => 0, by simp,z,hz,by simpa using ht⟩
      simp [he, f]
    | @insert i I hi ih =>
      have hf : f (insert i I) =
          fun x => f I x * factor L (atom q η p (σ i) x) := by
        funext x
        simp only [f, prod_insert hi]
        ring
      rw [hf]
      exact (tail_atom _ p (σ i) q L η (u i) rfl (reachable q R u I)
        _ (reach_insert hi hR)).trans ih
  exact aux univ

lemma tail_le_error (w v : ZMod m → ℝ) (C : ZMod m → Prop) :
    tail w C ≤ 2 * (errorSq w v / (m:ℝ)) + 2 * tail v C := by
  have hf (t) : rawFT (fun x => w x - v x) t = rawFT w t - rawFT v t := by
    simp only [rawFT, FT, Complex.ofReal_sub, mul_sub, sum_sub_distrib, sub_div]
  have he : ∑ t, ‖rawFT w t - rawFT v t‖^2 = errorSq w v / (m:ℝ) := by
    simp_rw [← hf]
    exact rawFT_sq _
  rw [← he, tail, tail, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  split
  · positivity
  · have h := norm_add_le (rawFT w t - rawFT v t) (rawFT v t)
    rw [sub_add_cancel] at h
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2,
      sq_nonneg (‖rawFT w t - rawFT v t‖ - ‖rawFT v t‖)]

lemma tail_concentration {L : ℕ} (hL : 32 ≤ L) {ε : ℝ} (he : 0 < ε)
    (he1 : ε ≤ 1) (heL : 8 ≤ ε * L) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m N q : ℕ) [NeZero m], m = q*N → 8*L^3 ≤ N →
    ∃ ψ : ZMod m → ℝ,
      (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      (∀ x, Near (N/4) x → ψ x = 1) ∧ (∀ x, ¬ Near N x → ψ x = 0) ∧
      ∀ p : ZMod m → ℝ, (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 →
        ∃ u : Fin (L^3) → ZMod m, (∀ i, u i = 0 ∨ Heavy q η p (u i)) ∧
        tail (Weight L ψ p) (Short q (L^4) u) ≤
          (22 * ε) * (SqTotal (Weight L ψ p) / (m:ℝ)) := by
  obtain ⟨η,hη,h⟩ := product_sample (by omega : 8 ≤ L) he he1 heL
  refine ⟨η,hη, ?_⟩
  intro m N q inst hm hN
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => (NeZero.ne m) (by simp [hm,h])
  have hNm : N ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_left _ hq
  obtain ⟨ψ,hψ0,hψ1,hψe,hz,hψ⟩ := smooth_exists hL he heL hm hN
  refine ⟨ψ,hψ0,hψ1,hψe,hz,?_⟩
  intro p hp hP
  obtain ⟨σ,hσ⟩ := h m N q hm hNm ψ p hψ0 hψ1 hψe hz hp hP
  let u (i) := centre q η p (σ i)
  refine ⟨u, ?_, ?_⟩
  · intro i
    dsimp [u, centre]
    split <;> simp_all only [true_or, or_true, eq_self]
  · have ht := tail_product σ q L (L^4) (Nat.one_le_pow _ _ (by omega))
      η ψ p
    have hw := ht.trans (hψ p hp hP)
    refine (tail_le_error _ (sampleFn q L η ψ p σ) _).trans ?_
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hσ (Nat.cast_nonneg _))
        (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    exact le_of_eq (by ring)

end GreenNeg.Mass
end

/- ### Passing from the full weight to its restriction

The complement of the set has normalized squared norm at most 1−γ.
Comparing the two pieces on the short sums and using the tail estimate
for the full weight gives a lower bound of γ²/12 for the restricted mass.
-/

noncomputable section
open Finset Filter
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg
namespace Mass

variable {m : ℕ} [NeZero m]

lemma normal_tail (w : ZMod m → ℝ) (C : ZMod m → Prop) (hw : 0 < SqTotal w)
    {δ : ℝ} (ht : tail w C ≤ δ * (SqTotal w / (m:ℝ))) :
    (∑ s, if C s then 0 else ‖FT (Normal w (fun _ => True)) s‖^2) ≤ δ := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hd := div_pos hw hm
  have he (s) : FT (Normal w (fun _ => True)) s =
      rawFT w s / (Real.sqrt (SqTotal w / (m:ℝ)):ℂ) := by
    simp only [FT, Normal, ite_true, rawFT, ← mul_div_assoc, ← sum_div]
    exact div_right_comm _ _ _
  simp_rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
     Real.sq_sqrt hd.le]
  calc
    _ = tail w C / (SqTotal w / (m:ℝ)) := by
      rw [tail, sum_div]
      refine sum_congr rfl fun s _ => ?_
      split <;> simp
    _ ≤ δ := (div_le_iff₀ hd).mpr ht

lemma normal_complement (w : ZMod m → ℝ) (E : ZMod m → Prop) (s : ZMod m) :
    FT (Normal w (fun _ => True)) s =
      FT (Normal w E) s + FT (Normal w (fun x => ¬E x)) s := by
  unfold FT
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : E x <;> simp [Normal,hx]

lemma normal_total (w : ZMod m → ℝ) (hw : 0 < SqTotal w) :
    (∑ s, ‖FT (Normal w (fun _ => True)) s‖^2) = 1 := by
  rw [FT_sq_normal _ _ hw]
  simp only [ite_true]
  exact div_self hw.ne'

lemma normal_rest (w : ZMod m → ℝ) (E : ZMod m → Prop) (hw : 0 < SqTotal w)
    {γ : ℝ} (hγ : γ * SqTotal w ≤ ∑ x, if E x then (w x)^2 else 0) :
    (∑ s, ‖FT (Normal w (fun x => ¬ E x)) s‖^2) ≤ 1-γ := by
  rw [FT_sq_normal _ _ hw, div_le_iff₀ hw]
  have hsum : (∑ x, if E x then (w x)^2 else 0) +
      (∑ x, @ite ℝ (¬ E x) (Classical.propDecidable _) ((w x)^2) 0) = SqTotal w := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : E x <;> simp [hx]
  rw [sub_mul, one_mul, le_sub_iff_add_le, add_comm]
  exact (add_le_add_left hγ _).trans hsum.le

lemma cut_young {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    (a b : ℂ) :
    γ * ‖a+b‖^2 ≤ (γ + γ^2/2)*‖b‖^2 + 3*‖a‖^2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  linarith [mul_le_mul_of_nonneg_left hh hγ.le, sq_nonneg (γ*‖b‖ - 2*‖a‖),
    mul_nonneg (sub_nonneg.mpr hγ1.le) (sq_nonneg ‖a‖)]

lemma capture (w : ZMod m → ℝ) (E C : ZMod m → Prop) (hw : 0 < SqTotal w)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    (hE : γ * SqTotal w ≤ ∑ x, if E x then (w x)^2 else 0)
    (ht : tail w C ≤ γ / 4 * (SqTotal w / (m:ℝ))) :
    γ^2 / 12 ≤ Piece (FT (Normal w E)) C := by
  let a := FT (Normal w E)
  let b := FT (Normal w (fun x => ¬ E x))
  let g := FT (Normal w (fun _ => True))
  have hh : ∀ s, γ * ‖g s‖^2 ≤ (γ + γ^2/2)*‖b s‖^2 +
      3*(if C s then ‖a s‖^2 else 0) + γ*(if C s then 0 else ‖g s‖^2) := by
    intro s
    by_cases hs : C s
    · simp only [hs, ite_true, mul_zero, add_zero]
      unfold g
      rw [normal_complement w E]
      exact cut_young hγ hγ1 _ _
    · simp only [ite_eq_right hs, mul_zero, add_zero]
      exact le_add_of_nonneg_left (by positivity)
  have hsum := sum_le_sum (s:=univ) fun s _ => hh s
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  unfold g b a at hsum
  rw [normal_total w hw, mul_one] at hsum
  have hr := normal_rest w E hw hE
  have ht' := normal_tail w C hw ht
  unfold Piece
  linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ γ+γ^2/2 by positivity),
    mul_le_mul_of_nonneg_left ht' hγ.le, show 0 ≤ γ^3 by positivity]

end Mass

theorem massSpec : MassSpec := by
  intro γ hγ hγ1
  refine ⟨γ^2/12, by positivity, ?_⟩
  let ε := γ/100
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := by unfold ε; linarith
  obtain ⟨L₀,hL₀⟩ := exists_nat_gt (8 / ε)
  filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop L₀] with L hL hL'
  have heL : 8 ≤ ε * L := by
    have hlo : (L₀:ℝ) ≤ L := by exact_mod_cast hL'
    linarith [(div_lt_iff₀ he).mp hL₀,
      mul_le_mul_of_nonneg_left hlo he.le]
  obtain ⟨η,hη,h⟩ := Mass.tail_concentration hL he he1 heL
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_ge_atTop (8*L^3)] with N hN
  intro m q inst hm _hq
  obtain ⟨ψ,hψ0,hψ1,hψe,hz,hψ⟩ := h m N q hm hN
  refine ⟨ψ,hψ0,hψ1,hψe,hz,?_⟩
  intro p hp hP E w hw hE
  obtain ⟨u,hu,ht⟩ := hψ p hp hP
  refine ⟨L^3, Nat.pow_le_pow_right (by omega) (by omega),u,hu,
    Mass.capture w E _ hw hγ hγ1 hE ?_⟩
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact ht.trans (mul_le_mul_of_nonneg_right (by unfold ε; linarith) (div_pos hw hm').le)

end GreenNeg
end

/- ## 4. Detection from the four copies of each coefficient pair

For the Fourier transform F of the normalized weighted class, set

    Cⱼ(t) = ∑ᵥ K(v) F(aⱼ t + v) conj(F((aⱼ − c)t + v)).

The four copies of each pair give ∑ₜ ∏ⱼ Cⱼ(t)⁴ = 0 by orthogonality if the
class avoids the equation. Compare this with the nonnegative expression
obtained by replacing F by |F|. The two arguments of F differ by c t for
every j. By Parseval, low energy at c t controls the translation error for
all four factors at once. If a factor has little local mass, we instead
bound the entire product by Cauchy–Schwarz.

The kernel K counts differences in a box. Choosing the scale of the box
lets us compare the total error to the positive contribution from the
short sums in section 3. The resulting `pairedDetection` gives one t with
large energy at c t and large local Fourier mass at the required shifts.
-/

noncomputable section
open Filter
open scoped BigOperators
namespace GreenNeg

/-- Avoidance with Fourier mass on a short sum set forces one frequency whose
phase has large energy and whose coefficient multiples carry large local mass. -/
def PairedDetection : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧
   ∀ᶠ L : ℕ in atTop, ∀ (q N m : ℕ) [NeZero m], m = q * N → 16 ≤ q → L^60 ≤ N →
   ∀ (a : Fin 4 → ZMod m) (c : ZMod m), a 0 = 1 → GridOK q L (a 1) →
   ∀ (n : ℕ), n ≤ L^4 → ∀ (u : Fin n → ZMod m)
      (E : ZMod m → Prop) (w : ZMod m → ℝ), Avoid a c E → 0 < SqTotal w →
      γ ≤ Piece (FT (Normal w E)) (Short q (L^4) u) →
      ∃ t : ZMod m, δ < Energy w (c*t) ∧
       (∀ j : Fin 4, δ < Piece (fun v => FT (Normal w E) (a j*t + v)) (Short q (L^24) u)) ∧
       δ < Piece (fun v => FT (Normal w E) ((a 0 - c)*t + v)) (Short q (L^24) u)

end GreenNeg
end

noncomputable section
open scoped BigOperators ComplexConjugate
open Finset
namespace GreenNeg.Pair

/- The fourth moment separates two estimates by Cauchy-Schwarz. The mass on
the support of the kernel detects a large Fourier coefficient set, while the
weighted square sum can be averaged without losing a factor for the size of
that support. The phase error is controlled by a translated L² difference. -/

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Two applications of Cauchy--Schwarz, with the support separated. -/
lemma quartic_cs (K P : ι → ℝ) (Ω : Finset ι)
    (hs : ∀ i, i ∉ Ω → K i = 0) (hp : ∀ i, 0 ≤ P i)
    {A B : ℝ} (ha : (∑ i ∈ Ω, P i) ^ 2 ≤ A)
    (hb : (∑ i, K i ^ 2 * P i) ^ 2 ≤ B) :
    (∑ i, K i * P i) ^ 4 ≤ A * B := by
  have h1 : (∑ i, K i * P i) = ∑ i ∈ Ω, K i * P i :=
    (Finset.sum_subset (Finset.subset_univ Ω)
       (fun i _ hi => by rw [hs i hi, zero_mul])).symm
  have h2 : (∑ i ∈ Ω, K i ^ 2 * P i) = ∑ i, K i ^ 2 * P i :=
    Finset.sum_subset (Finset.subset_univ Ω)
       (fun i _ hi => by simp [hs i hi])
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Ω
    (r := fun i => K i * P i) (f := P) (g := fun i => K i ^ 2 * P i)
    (fun i _ => hp i) (fun i _ => mul_nonneg (sq_nonneg _) (hp i))
    (fun i _ => by ring_nf; exact le_rfl)
  rw [h2] at h
  rw [h1, show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul ha hb (sq_nonneg _) ((sq_nonneg _).trans ha)

def mass (Ω : Finset ι) (f : ι → ℂ) : ℝ := ∑ i ∈ Ω, ‖f i‖ ^ 2

def energy (K : ι → ℝ) (f : ι → ℂ) : ℝ := ∑ i, K i ^ 2 * ‖f i‖ ^ 2

def upper (K : ι → ℝ) (f g : ι → ℂ) : ℝ := ∑ i, K i * (‖f i‖ * ‖g i‖)

def corr (K : ι → ℝ) (f g : ι → ℂ) : ℂ := ∑ i, (K i : ℂ) * (f i * conj (g i))

omit [Fintype ι] in
lemma mass_nonneg (Ω : Finset ι) (f : ι → ℂ) : 0 ≤ mass Ω f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma energy_nonneg (K : ι → ℝ) (f : ι → ℂ) : 0 ≤ energy K f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma upper_nonneg {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i) (f g : ι → ℂ) :
    0 ≤ upper K f g :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hk i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma norm_corr_le_upper {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i) (f g : ι → ℂ) :
    ‖corr K f g‖ ≤ upper K f g := by
  unfold corr upper
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk i),
      norm_mul, Complex.norm_conj]

lemma energy_cs (K : ι → ℝ) (f g : ι → ℂ) :
    (∑ i, K i ^ 2 * (‖f i‖ * ‖g i‖)) ^ 2 ≤ energy K f * energy K g := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (f := fun i => K i ^ 2 * ‖f i‖ ^ 2) (g := fun i => K i ^ 2 * ‖g i‖ ^ 2)
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

lemma upper_four (K : ι → ℝ) (Ω : Finset ι) (hs : ∀ i, i ∉ Ω → K i = 0)
    (f g : ι → ℂ) :
    upper K f g ^ 4 ≤ (mass Ω f * mass Ω g) * (energy K f * energy K g) :=
  quartic_cs K (fun i => ‖f i‖ * ‖g i‖) Ω hs
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.sum_mul_sq_le_sq_mul_sq Ω (fun i => ‖f i‖) (fun i => ‖g i‖))
    (energy_cs K f g)

def shiftErr (a b : ℂ) : ℝ := ‖a * conj b - (↑(‖a‖ * ‖b‖) : ℂ)‖

lemma shiftErr_le (a b : ℂ) : shiftErr a b ≤ 2 * (‖a‖ * ‖b‖) := by
  unfold shiftErr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b)), two_mul]

lemma shiftErr_le_diff (a b : ℂ) : shiftErr a b ≤ 2 * (‖a‖ * ‖a - b‖) := by
  have heq : a * conj a = ((‖a‖ * ‖a‖ : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]
  have ht := norm_sub_le_norm_sub_add_norm_sub (a * conj b)
    (a * conj a) ((‖a‖ * ‖b‖ : ℝ) : ℂ)
  unfold shiftErr
  apply ht.trans
  rw [← mul_sub, ← map_sub, norm_mul, Complex.norm_conj, norm_sub_rev b a, heq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub,
      abs_mul, abs_of_nonneg (norm_nonneg a), two_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b) (norm_nonneg a))

lemma corr_diff_four {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i) (f g : ι → ℂ)
    (hf : (∑ i, ‖f i‖ ^ 2) ≤ 1) {d : ℝ} (hd : (∑ i, ‖f i - g i‖ ^ 2) ≤ d) :
    ‖corr K f g - (upper K f g : ℂ)‖ ^ 4 ≤ 16 * d * (energy K f * energy K g) := by
  have ht : ‖corr K f g - (upper K f g : ℂ)‖ ≤
      ∑ i, K i * shiftErr (f i) (g i) := by
    unfold corr upper
    rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_of_nonneg (hk i)]
    rfl
  have ha : (∑ i, shiftErr (f i) (g i)) ^ 2 ≤ 4 * d := by
    have hss := Finset.sum_le_sum (s := univ) (fun i _ => shiftErr_le_diff (f i) (g i))
    rw [← Finset.mul_sum] at hss
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hss 2).trans ?_
    rw [mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun i => ‖f i‖) (fun i => ‖f i - g i‖)).trans ?_
    simpa only [one_mul] using mul_le_mul hf hd
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
  have hb : (∑ i, K i ^ 2 * shiftErr (f i) (g i)) ^ 2 ≤
      4 * (energy K f * energy K g) := by
    have ht' : (∑ i, K i ^ 2 * shiftErr (f i) (g i)) ≤
        2 * ∑ i, K i ^ 2 * (‖f i‖ * ‖g i‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (shiftErr_le _ _) (sq_nonneg _)
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (norm_nonneg _)) ht' 2).trans ?_
    rw [mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (energy_cs K f g) (by norm_num)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 4).trans ?_
  refine (quartic_cs K (fun i => shiftErr (f i) (g i)) univ
      (fun i h => False.elim (h (mem_univ _))) (fun i => norm_nonneg _) ha hb).trans ?_
  exact le_of_eq (by ring)

lemma pow_diff_le (a b : ℂ) (n : ℕ) (h : ‖a‖ ≤ ‖b‖) :
    ‖a ^ (n+1) - b ^ (n+1)‖ ≤ (n+1:ℕ) * ‖a-b‖ * ‖b‖^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n+1+1) - b ^ (n+1+1) =
      (a ^ (n+1) - b ^ (n+1))*a + b ^ (n+1)*(a-b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    refine (add_le_add (mul_le_mul ih h (norm_nonneg _)
      (by positivity)) le_rfl).trans ?_
    push_cast
    exact le_of_eq (by ring)

lemma corr_pow_err {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i)
    (f g : ι → ℂ) (hf : (∑ i, ‖f i‖ ^ 2) ≤ 1)
    (hu : upper K f g ^ 4 ≤ energy K f * energy K g)
    {ε : ℝ} (he : 0 ≤ ε) (hd : (∑ i, ‖f i - g i‖ ^ 2) ≤ ε^4) :
    ‖corr K f g ^ 4 - (upper K f g : ℂ) ^ 4‖ ≤
      8 * ε * (energy K f * energy K g) := by
  have hu' := upper_nonneg hk f g
  have hw := mul_nonneg (energy_nonneg K f) (energy_nonneg K g)
  have hc : ‖corr K f g‖ ≤ ‖(upper K f g : ℂ)‖ := by
    rw [Complex.norm_of_nonneg hu']
    exact norm_corr_le_upper hk f g
  refine (pow_diff_le _ _ 3 hc).trans ?_
  rw [Complex.norm_of_nonneg hu']
  norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity) ?_
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm 3 4, pow_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (corr_diff_four hk f g hf hd) (by positivity))
    (pow_le_pow_left₀ (by positivity) hu 3)
    (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Weighted

section Product

variable {I : Type*}

lemma prod_err {A B : I → ℂ} {W : I → ℝ} (hw : ∀ i, 0 ≤ W i)
    (ha : ∀ i, ‖A i‖ ≤ W i) (hb : ∀ i, ‖B i‖ ≤ W i)
    {ε : ℝ} (he : 0 ≤ ε) (hd : ∀ i, ‖A i - B i‖ ≤ ε * W i)
    (s : Finset I) :
    ‖(∏ i ∈ s, A i) - ∏ i ∈ s, B i‖ ≤ s.card * ε * ∏ i ∈ s, W i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hm : 0 ≤ ∏ j ∈ s, W j := Finset.prod_nonneg (fun _ _ => hw _)
    have hA : ‖∏ j ∈ s, A j‖ ≤ ∏ j ∈ s, W j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => ha _
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi]
    rw [show A i * ∏ j ∈ s, A j - B i * ∏ j ∈ s, B j =
      (A i - B i) * (∏ j ∈ s, A j) + B i * ((∏ j ∈ s, A j) - ∏ j ∈ s, B j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add
      (mul_le_mul (hd i) hA (norm_nonneg _) (mul_nonneg he (hw i)))
      (mul_le_mul (hb i) ih (norm_nonneg _) (hw i))).trans ?_
    push_cast
    exact le_of_eq (by ring)

lemma prod_small {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) {s : Finset I} {ε : ℝ}
    (he : 0 ≤ ε) {i : I} (hi : i ∈ s) (h : f i ≤ ε * g i) :
    ∏ j ∈ s, f j ≤ ε * ∏ j ∈ s, g j := by
  classical
  rw [← Finset.mul_prod_erase s _ hi, ← Finset.mul_prod_erase s g hi, ← mul_assoc]
  exact mul_le_mul h
    (Finset.prod_le_prod₀ (fun _ _ => hf _) fun _ _ => hfg _)
    (Finset.prod_nonneg (fun _ _ => hf _)) (mul_nonneg he ((hf i).trans (hfg i)))

lemma prod_err_small {A B : I → ℂ} {W U : I → ℝ}
    (ha : ∀ i, ‖A i‖ ≤ U i) (hb : ∀ i, ‖B i‖ ≤ U i)
    (hu : ∀ i, U i ≤ W i) {s : Finset I} {ε : ℝ}
    (he : 0 ≤ ε) {i : I} (hi : i ∈ s) (h : U i ≤ ε * W i) :
    ‖(∏ j ∈ s, A j) - ∏ j ∈ s, B j‖ ≤ 2 * ε * ∏ j ∈ s, W j := by
  have hU := prod_small (fun j => (norm_nonneg _).trans (ha j)) hu he hi h
  refine (norm_sub_le _ _).trans ?_
  rw [norm_prod, norm_prod, mul_assoc, two_mul]
  exact add_le_add
    ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => ha _).trans hU)
    ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hb _).trans hU)

end Product

end GreenNeg.Pair
end

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace GreenNeg.Pair

/- A Gram representation shows that independently translating the eight
arguments of the kernel can only decrease their joint sum. Expanding the
weights as convex combinations gives the same bound for weightedVolume. -/

/-- Explicit Gram representation of a real kernel on a set. -/
def Gram {X : Type} (F : X → X → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : X → ι → ℝ), ∀ x y, F x y = ∑ i, v x i * v y i

section Gram
variable {X Y : Type} {F G : X → X → ℝ}

lemma Gram.subst (h : Gram F) (f : Y → X) : Gram (fun x y => F (f x) (f y)) := by
  obtain ⟨ι, hi, v, hv⟩ := h
  exact ⟨ι, hi, fun x => v (f x), fun x y => hv _ _⟩

lemma Gram.mul (h : Gram F) (h' : Gram G) : Gram (fun x y => F x y * G x y) := by
  obtain ⟨ι, hi, v, hv⟩ := h
  obtain ⟨κ, hk, w, hw⟩ := h'
  refine ⟨ι × κ, inferInstance, fun x i => v x i.1 * w x i.2, ?_⟩
  intro x y
  dsimp only
  rw [hv, hw, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Gram.sq (h : Gram F) : Gram (fun x y => F x y ^ 2) := by
  simpa only [pow_two] using h.mul h

lemma Gram.prod {I : Type} [Fintype I] {H : I → X → X → ℝ} (h : ∀ i, Gram (H i)) :
    Gram (fun x y => ∏ i, H i x y) := by
  classical
  induction (univ : Finset I) using Finset.induction_on with
  | empty =>
    exact ⟨Unit, inferInstance, fun _ _ => 1, by simp⟩
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i).mul ih

lemma Gram.averaged [Fintype Y] (h : Gram F) (f g : Y → X) :
    2 * (∑ t, ∑ u, F (f t) (g u)) ≤
      (∑ t, ∑ u, F (f t) (f u)) + ∑ t, ∑ u, F (g t) (g u) := by
  obtain ⟨ι, hi, v, hv⟩ := h
  have hsum (p q : Y → X) :
      (∑ t, ∑ u, F (p t) (q u)) = ∑ i, (∑ t, v (p t) i) * ∑ u, v (q u) i := by
    simp_rw [hv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i t => ∑ u, v (p t) i * v (q u) i)]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
  rw [hsum, hsum, hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg ((∑ t, v (f t) i) - ∑ t, v (g t) i)]

lemma Gram.symm (h : Gram F) (x y : X) : F x y = F y x := by
  obtain ⟨ι, hi, v, hv⟩ := h
  rw [hv, hv]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
end Gram

section Translation
variable {m : ℕ} [NeZero m]

def volume (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ) : ℝ :=
  ∑ t, ∏ j, K (a j * t) ^ 2 * K ((a j - c) * t) ^ 2

def GramKernel (K : ZMod m → ℝ) : Prop :=
  Gram (fun x y => K (x - y))

omit [NeZero m] in
lemma GramKernel.even {K : ZMod m → ℝ} (hk : GramKernel K) (x : ZMod m) :
    K (-x) = K x := by
  simpa using Gram.symm hk 0 x

lemma volume_nonneg (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ) :
    0 ≤ volume a c K :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma sum_sub_sum (f : ZMod m → ℝ) :
    (∑ t, ∑ u, f (t-u)) = (m:ℝ) * ∑ t, f t := by
  rw [Finset.sum_comm]
  have hz (u : ZMod m) : (∑ t, f (t-u)) = ∑ t, f t := by
    simpa only [Equiv.coe_addRight, sub_eq_add_neg] using
      Equiv.sum_comp (Equiv.addRight (-u)) f
  simp_rw [hz, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

lemma translated_volume {K : ZMod m → ℝ} (hk : GramKernel K)
    (a : Fin 4 → ZMod m) (c : ZMod m) (s : Fin 4 → ZMod m × ZMod m) :
    (∑ t, ∏ j, K (a j * t - (s j).1)^2 * K ((a j - c) * t - (s j).2)^2) ≤ volume a c K := by
  let key := fun (f : Fin 4 → ZMod m × ZMod m) (t : ZMod m) (j : Fin 4) =>
    (a j * t + (f j).1, (a j - c) * t + (f j).2)
  let Φ := fun (f g : Fin 4 → ZMod m × ZMod m) =>
      ∏ j, K ((f j).1 - (g j).1)^2 * K ((f j).2 - (g j).2)^2
  have hg : Gram Φ := by
    apply Gram.prod (I := Fin 4) (X := Fin 4 → ZMod m × ZMod m)
      (H := fun j f g => K ((f j).1 - (g j).1)^2 * K ((f j).2 - (g j).2)^2)
    intro j
    exact ((Gram.subst hk fun f : Fin 4 → ZMod m × ZMod m => (f j).1).sq).mul
      ((Gram.subst hk fun f : Fin 4 → ZMod m × ZMod m => (f j).2).sq)
  have hdiag (f : Fin 4 → ZMod m × ZMod m) :
      (∑ t, ∑ u, Φ (key f t) (key f u)) = (m:ℝ) * volume a c K := by
    unfold volume
    rw [← sum_sub_sum]
    simp only [Φ, key, add_sub_add_right_eq_sub, mul_sub]
  have hoff :
      (∑ t, ∑ u, Φ (key 0 t) (key s u)) =
        (m:ℝ) * (∑ t, ∏ j, K (a j * t - (s j).1)^2 * K ((a j - c) * t - (s j).2)^2) := by
    rw [← sum_sub_sum]
    simp only [Φ, key, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero,
      sub_add_eq_sub_sub, mul_sub]
  have h := hg.averaged (key 0) (key s)
  rw [hdiag, hdiag, hoff] at h
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  exact le_of_mul_le_mul_left (by linarith) hm

lemma energy_expand {K : ZMod m → ℝ} (hk : GramKernel K) (F : ZMod m → ℂ) (z : ZMod m) :
    energy K (fun v => F (z+v)) = ∑ u, ‖F u‖ ^ 2 * K (z-u)^2 := by
  rw [← Equiv.sum_comp (Equiv.addLeft z) (fun u => ‖F u‖ ^ 2 * K (z-u)^2)]
  unfold energy
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Equiv.coe_addLeft, sub_add_cancel_left, hk.even, mul_comm]

lemma energy_pair_expand {K : ZMod m → ℝ} (hk : GramKernel K) (F : ZMod m → ℂ) (z z' : ZMod m) :
    energy K (fun v => F (z+v)) * energy K (fun v => F (z'+v)) =
      ∑ u : ZMod m × ZMod m, (‖F u.1‖ ^ 2 * ‖F u.2‖ ^ 2) * (K (z-u.1)^2 * K (z'-u.2)^2) := by
  rw [energy_expand hk, energy_expand hk, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

def weightedVolume (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ) (F : ZMod m → ℂ) : ℝ :=
  ∑ t, ∏ j, energy K (fun v => F (a j * t + v)) *
                 energy K (fun v => F ((a j - c) * t + v))

lemma weightedVolume_le {K : ZMod m → ℝ} (hk : GramKernel K)
    (a : Fin 4 → ZMod m) (c : ZMod m) (F : ZMod m → ℂ) (hf : (∑ u, ‖F u‖^2) ≤ 1) :
    weightedVolume a c K F ≤ volume a c K := by
  let w (u : ZMod m × ZMod m) := ‖F u.1‖ ^ 2 * ‖F u.2‖ ^ 2
  let T (j : Fin 4) (t : ZMod m) (u : ZMod m × ZMod m) :=
      K (a j * t - u.1)^2 * K ((a j-c) * t - u.2)^2
  have hw : ∀ u, 0 ≤ w u := fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hw1 : (∑ u, w u) ≤ 1 := by
    unfold w
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul hf hf
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
  have hw2 : (∑ v : Fin 4 → ZMod m × ZMod m, ∏ j, w (v j)) ≤ 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin 4 => ZMod m × ZMod m)
        (fun _ : Fin 4 => w), Finset.prod_const]
    exact pow_le_one₀ (Finset.sum_nonneg fun u _ => hw u) hw1
  have expand (t : ZMod m) :
      (∏ j, energy K (fun v => F (a j * t + v)) *
                 energy K (fun v => F ((a j - c) * t + v))) =
      ∑ v : Fin 4 → ZMod m × ZMod m, (∏ j, w (v j)) * ∏ j, T j t (v j) := by
    simp_rw [energy_pair_expand hk]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun v _ => Finset.prod_mul_distrib
  unfold weightedVolume
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ v : Fin 4 → ZMod m × ZMod m, (∏ j, w (v j)) * volume a c K := by
      refine Finset.sum_le_sum fun v _ => ?_
      exact mul_le_mul_of_nonneg_left (translated_volume hk a c v)
        (Finset.prod_nonneg fun _ _ => hw _)
    _ ≤ volume a c K := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (volume_nonneg _ _ _) hw2

end Translation
end GreenNeg.Pair
end

noncomputable section
open Finset
open scoped BigOperators
namespace GreenNeg.Pair

/- The kernel counts differences of pairs of points in an integer box,
pushed forward to the cyclic group. We keep multiplicities even if the
generators satisfy relations. A short shift translates the first point of
each pair injectively into a larger box. -/

variable {m : ℕ}

section Auto

variable {X : Type} (D : Finset X) (key : X → ZMod m)

def fibre (z : ZMod m) : Finset (X × X) :=
  (D ×ˢ D).filter fun p => key p.1 - key p.2 = z

def ac (z : ZMod m) : ℝ := (fibre D key z).card

lemma mem_fibre {x : X × X} {z : ZMod m} :
    x ∈ fibre D key z ↔ (x.1 ∈ D ∧ x.2 ∈ D) ∧ key x.1 - key x.2 = z := by
  simp only [fibre, mem_filter, mem_product]

lemma ac_nonneg (z : ZMod m) : 0 ≤ ac D key z := Nat.cast_nonneg _

lemma card_le_ac_zero : (D.card : ℝ) ≤ ac D key 0 := by
  unfold ac
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun x => (x,x)) ?_ ?_)
  · intro x hx
    exact (mem_fibre _ _).2 ⟨⟨hx,hx⟩, sub_self _⟩
  · intro x _ y _ h
    exact (Prod.mk.inj h).1

lemma ac_gram [NeZero m] : GramKernel (ac D key) := by
  let v (x r : ZMod m) := ∑ i ∈ D, if x-key i = r then (1:ℝ) else 0
  refine ⟨ZMod m, inferInstance, v, ?_⟩
  intro x y
  dsimp only
  have hv (p q : ZMod m) :
      (∑ r : ZMod m, (if x-p = r then (1:ℝ) else 0) *
       (if y-q = r then (1:ℝ) else 0)) = if p-q = x-y then 1 else 0 := by
    have he : y - q = x - p ↔ p - q = x - y := by
      rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add, add_comm y]
    simp [← he, show x-p = y-q ↔ y-q = x-p from eq_comm]
  simp only [ac, fibre, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_product, v, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := D), Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := univ)]
  exact Finset.sum_congr rfl fun j _ => (hv (key j) (key i)).symm

end Auto

section Boxes

variable {n : ℕ}

def seg (h : ℕ) : Finset ℤ := Finset.Icc (-(h:ℤ)) h
def words (n h : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => seg h
def box (n q h : ℕ) : Finset ((Fin n → ℤ) × ℤ) := words n h ×ˢ seg (q*h)

lemma mem_seg {z : ℤ} {h : ℕ} : z ∈ seg h ↔ z.natAbs ≤ h := by
  rw [seg, mem_Icc]
  omega

lemma card_seg (h : ℕ) : (seg h).card = 2*h+1 := by
  rw [seg, Int.card_Icc]
  omega

lemma mem_words {h : ℕ} {x : Fin n → ℤ} : x ∈ words n h ↔ ∀ i, (x i).natAbs ≤ h := by
  simp only [words, Fintype.mem_piFinset, mem_seg]

lemma card_words (n h : ℕ) : (words n h).card = (2*h+1)^n := by
  simp only [words, Fintype.card_piFinset, card_seg, Finset.prod_const, card_univ, Fintype.card_fin]

lemma card_box (n q h : ℕ) : (box n q h).card = (2*h+1)^n * (2*(q*h)+1) := by
  rw [box, Finset.card_product, card_words, card_seg]

lemma mem_box {q h : ℕ} {x : (Fin n → ℤ) × ℤ} :
    x ∈ box n q h ↔ (∀ i, (x.1 i).natAbs ≤ h) ∧ x.2.natAbs ≤ q*h := by
  simp only [box, mem_product, mem_words, mem_seg]

def wordVal (u : Fin n → ZMod m) (k : Fin n → ℤ) : ZMod m := ∑ i, k i • u i

def keyVal (u : Fin n → ZMod m) (x : (Fin n → ℤ) × ℤ) : ZMod m :=
  wordVal u x.1 + (x.2 : ZMod m)

lemma keyVal_add (u : Fin n → ZMod m) (x y : (Fin n → ℤ) × ℤ) :
    keyVal u (x + y) = keyVal u x + keyVal u y := by
  simp only [keyVal, wordVal, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul,
    Finset.sum_add_distrib, Int.cast_add]
  abel

lemma keyVal_sub (u : Fin n → ZMod m) (x y : (Fin n → ℤ) × ℤ) :
    keyVal u (x - y) = keyVal u x - keyVal u y := by
  simp only [keyVal, wordVal, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_smul,
    Finset.sum_sub_distrib, Int.cast_sub]
  abel

lemma box_of_short {q R : ℕ} {u : Fin n → ZMod m} {t : ZMod m} (ht : Short q R u t) :
    ∃ x ∈ box n q R, keyVal u x = t := by
  obtain ⟨k, hk, z, hz, he⟩ := ht
  exact ⟨(k,z), mem_box.mpr ⟨hk,hz⟩, he.symm⟩

lemma short_of_box {q R : ℕ} {x : (Fin n → ℤ) × ℤ} (u : Fin n → ZMod m)
    (hx : x ∈ box n q R) : Short q R u (keyVal u x) :=
  ⟨x.1, (mem_box.mp hx).1, x.2, (mem_box.mp hx).2, rfl⟩

lemma box_mono {q h H : ℕ} (n : ℕ) (hle : h ≤ H) : box n q h ⊆ box n q H := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_box.mp hx
  exact mem_box.mpr ⟨fun i => (h1 i).trans hle, h2.trans (Nat.mul_le_mul_left _ hle)⟩

lemma box_add {q h R : ℕ} {x y : (Fin n → ℤ) × ℤ}
    (hx : x ∈ box n q h) (hy : y ∈ box n q R) :
    x+y ∈ box n q (h+R) := by
  obtain ⟨h1,h2⟩ := mem_box.mp hx
  obtain ⟨h3,h4⟩ := mem_box.mp hy
  rw [mem_box, Nat.mul_add]
  exact ⟨fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h1 i) (h3 i)),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add h2 h4)⟩

lemma box_sub {q h R : ℕ} {x y : (Fin n → ℤ) × ℤ}
    (hx : x ∈ box n q h) (hy : y ∈ box n q R) :
    x-y ∈ box n q (h+R) := by
  obtain ⟨h1,h2⟩ := mem_box.mp hx
  obtain ⟨h3,h4⟩ := mem_box.mp hy
  rw [mem_box, Nat.mul_add]
  exact ⟨fun i => (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (h1 i) (h3 i)),
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add h2 h4)⟩

def boxKernel (q h : ℕ) (u : Fin n → ZMod m) : ZMod m → ℝ :=
  ac (box n q h) (keyVal u)

lemma boxKernel_nonneg (q h : ℕ) (u : Fin n → ZMod m) (z : ZMod m) :
    0 ≤ boxKernel q h u z := ac_nonneg _ _ _

lemma boxKernel_gram [NeZero m] (q h : ℕ) (u : Fin n → ZMod m) :
    GramKernel (boxKernel q h u) := ac_gram _ _

lemma boxKernel_lower (q : ℕ) {h : ℕ} (hh : 1 ≤ h) (u : Fin n → ZMod m) :
    (q:ℝ) ≤ boxKernel q h u 0 := by
  have hD : q ≤ (box n q h).card := by
    rw [card_box]
    have hw : 1 ≤ (2*h+1)^n := Nat.one_le_pow _ _ (by omega)
    have ht : q ≤ q*h := Nat.le_mul_of_pos_right q hh
    exact (show q ≤ 2*(q*h)+1 by omega).trans (Nat.le_mul_of_pos_left _ hw)
  exact (Nat.cast_le.mpr hD).trans (card_le_ac_zero (box n q h) (keyVal u))

lemma boxKernel_support {q h : ℕ} {u : Fin n → ZMod m} {z : ZMod m}
    (hz : boxKernel q h u z ≠ 0) : Short q (h+h) u z := by
  have hpos : 0 < boxKernel q h u z := lt_of_le_of_ne (boxKernel_nonneg _ _ _ _) (Ne.symm hz)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨⟨hx1,hx2⟩,he⟩ := (mem_fibre _ _).mp hx
  rw [← he, ← keyVal_sub]
  exact short_of_box u (box_sub hx1 hx2)

lemma boxKernel_shift {q R : ℕ} (h : ℕ) {u : Fin n → ZMod m} {t : ZMod m}
    (ht : Short q R u t) (z : ZMod m) :
    boxKernel q h u z ≤ boxKernel q (h+R) u (z+t) := by
  obtain ⟨x,hx,he⟩ := box_of_short ht
  unfold boxKernel ac
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun p => (p.1+x, p.2)) ?_ ?_)
  · intro p hp
    obtain ⟨⟨h1,h2⟩,hz⟩ := (mem_fibre _ _).mp hp
    refine (mem_fibre _ _).mpr ⟨⟨box_add h1 hx, box_mono n (Nat.le_add_right h R) h2⟩, ?_⟩
    dsimp only
    rw [keyVal_add, he, ← hz]
    abel
  · intro p _ p' _ hpp
    exact Prod.ext (add_right_cancel (Prod.mk.inj hpp).1) (Prod.mk.inj hpp).2

lemma cast_eq_of_seg {B : ℕ} (hm : 2*B < m) {x y : ℤ} (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B)
    (h : (x : ZMod m) = (y : ZMod m)) : x = y := by
  have hd := ((ZMod.intCast_eq_intCast_iff x y m).mp h).dvd
  have hs := Int.natAbs_sub_le y x
  have hlt : (y-x).natAbs < (m:ℤ).natAbs := by rw [Int.natAbs_natCast]; omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)).symm

lemma boxKernel_upper {q h : ℕ} (hm : 2*(q*h) < m) (u : Fin n → ZMod m) (z : ZMod m) :
    boxKernel q h u z ≤ ↑(((2*h+1)^n * (2*(q*h)+1)) * (2*h+1)^n) := by
  have ht : (fibre (box n q h) (keyVal u) z).card ≤ ((box n q h) ×ˢ words n h).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1,p.2.1)) ?_ ?_
    · intro p hp
      obtain ⟨⟨h1,h2⟩,_⟩ := (mem_fibre _ _).mp hp
      exact Finset.mem_product.mpr ⟨h1, (Finset.mem_product.mp h2).1⟩
    · rintro ⟨x,y⟩ hp ⟨x',y'⟩ hp' e
      obtain ⟨ex,ey⟩ := Prod.mk.inj e
      dsimp only at ex ey
      subst x'
      obtain ⟨⟨_,h2⟩,he⟩ := (mem_fibre _ _).mp hp
      obtain ⟨⟨_,h2'⟩,he'⟩ := (mem_fibre _ _).mp hp'
      have hkey : keyVal u y = keyVal u y' := sub_right_injective (he.trans he'.symm)
      unfold keyVal at hkey
      rw [ey] at hkey
      have hyy := cast_eq_of_seg hm (mem_box.mp h2).2 (mem_box.mp h2').2 (add_left_cancel hkey)
      exact Prod.ext rfl (Prod.ext ey hyy)
  rw [Finset.card_product, card_box, card_words] at ht
  exact Nat.cast_le.mpr ht

end Boxes
end GreenNeg.Pair
end

noncomputable section
open Finset
open scoped BigOperators Classical
namespace GreenNeg.Pair

/- Compare the kernel volumes at consecutive scales. Their ratio cannot
exceed two at every step. The lower and upper bounds each contain q^16,
so the choice of scale is independent of the size of the cyclic group. -/

variable {m : ℕ} [NeZero m] {n : ℕ}

lemma volume_lower (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ) :
    K 0 ^ 16 ≤ volume a c K := by
  unfold volume
  refine le_trans ?_ (Finset.single_le_sum
      (fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.mem_univ (0 : ZMod m)))
  simp only [mul_zero, Finset.prod_const, card_univ, Fintype.card_fin]
  exact le_of_eq (by ring)

lemma volume_upper (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ)
    (hk : ∀ z, 0 ≤ K z) {C : ℝ} (hC : ∀ z, K z ≤ C)
    {T : Finset (ZMod m)}
    (ht : ∀ t, K (a 0 * t) ≠ 0 → K (a 1 * t) ≠ 0 → t ∈ T) :
    volume a c K ≤ T.card * C^16 := by
  let g (t : ZMod m) (j : Fin 4) := K (a j*t)^2 * K ((a j-c)*t)^2
  have heq : volume a c K = ∑ t ∈ T, ∏ j, g t j := by
    refine (Finset.sum_subset (s₁ := T) (s₂ := univ)
      (f := fun t => ∏ j, g t j) (Finset.subset_univ _) ?_).symm
    intro t _ h
    by_cases hz : K (a 0 * t) = 0
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [g,hz])
    · have ho : K (a 1 * t) = 0 := by_contra fun h' => h (ht t hz h')
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [g,ho])
  rw [heq, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun t _ => ?_
  calc
    _ ≤ ∏ _j : Fin 4, C^2 * C^2 :=
      Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun _ _ => mul_le_mul (pow_le_pow_left₀ (hk _) (hC _) 2)
          (pow_le_pow_left₀ (hk _) (hC _) 2) (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      rw [Finset.prod_const, card_univ, Fintype.card_fin]
      ring

lemma centre_cover {q L : ℕ} {a : ZMod m} (hg : GridOK q L a)
    (u : Fin n → ZMod m) {R : ℕ} (hR : R ≤ L^40) :
    ∃ T : Finset (ZMod m),
      (∀ t, Short q R u t → Short q R u (a*t) → t ∈ T) ∧
      T.card ≤ ((2*R+1)^n * (2*R+1)^n) * (1024*(R+1)) := by
  let G (p : (Fin n → ℤ) × (Fin n → ℤ)) :=
    univ.filter fun t => Near (q*R) (t - wordVal u p.1) ∧ Near (q*R) (a*t - wordVal u p.2)
  let S := (words n R ×ˢ words n R)
  refine ⟨S.biUnion G, ?_, ?_⟩
  · rintro t ⟨x,hx,z,hz,he⟩ ⟨y,hy,z',hz',he'⟩
    refine Finset.mem_biUnion.mpr ⟨(x,y), Finset.mem_product.mpr
       ⟨mem_words.mpr hx, mem_words.mpr hy⟩, Finset.mem_filter.mpr
       ⟨Finset.mem_univ _, ⟨z,hz,?_⟩, ⟨z',hz',?_⟩⟩⟩
    · simp only [he, wordVal, add_sub_cancel_left]
    · simp only [he', wordVal, add_sub_cancel_left]
  · refine Finset.card_biUnion_le.trans ?_
    have h := Finset.sum_le_card_nsmul S (fun p => (G p).card) (1024*(R+1))
       (fun p _ => hg R hR _ _)
    simpa only [S, Finset.card_product, card_words, smul_eq_mul] using h

lemma boxKernel_v_upper {q L h : ℕ} (u : Fin n → ZMod m)
    {a : Fin 4 → ZMod m} (c : ZMod m) (ha : a 0 = 1) (hg : GridOK q L (a 1))
    (hR : h + h ≤ L^40) (hm : 2*(q*h) < m) {P : ℕ}
    (hP : (2*(h+h)+1)^n ≤ P) (hP' : 2*(h+h)+1 ≤ P)
    (hP'' : 1024 ≤ P) (hq : 1 ≤ q) :
    volume a c (boxKernel q h u) ≤ (P:ℝ)^52 * (q:ℝ)^16 := by
  obtain ⟨T,hT,hcard⟩ := centre_cover hg u hR
  have hnum : T.card ≤ P^4 := by
    refine hcard.trans ?_
    calc
      _ ≤ (P*P)*(P*P) :=
          Nat.mul_le_mul (Nat.mul_le_mul hP hP)
            (Nat.mul_le_mul hP'' (by omega))
      _ = _ := by ring
  have hbound : ∀ z, boxKernel q h u z ≤ (P:ℝ)^3 * q := by
    intro z
    refine (boxKernel_upper hm u z).trans ?_
    have hs : (2*h+1)^n ≤ P := (Nat.pow_le_pow_left (by omega) n).trans hP
    have hx : 2*(q*h)+1 ≤ P*q := by
      calc
        _ ≤ (2*h+1)*q := by nlinarith
        _ ≤ P*q := Nat.mul_le_mul_right _ (by omega)
    have hi : ((2*h+1)^n * (2*(q*h)+1)) * (2*h+1)^n ≤ P^3*q := by
      refine (Nat.mul_le_mul (Nat.mul_le_mul hs hx) hs).trans ?_
      exact le_of_eq (by ring)
    exact_mod_cast hi
  refine (volume_upper a c _ (boxKernel_nonneg q h u) hbound (T := T) ?_).trans ?_
  · intro t h0 h1
    rw [ha,one_mul] at h0
    exact hT t (boxKernel_support h0) (boxKernel_support h1)
  · calc
      _ ≤ (P:ℝ)^4 * ((P:ℝ)^3 * (q:ℝ))^16 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
      _ = _ := by ring

lemma scale_arithmetic {L i : ℕ} (hL : 8 ≤ L) (hi : i ≤ L^12) (hn : n ≤ L^4) :
    let h := 1 + i * L^4
    let P := 2^(L^8)
    h + h ≤ L^24 ∧ (2*(h+h)+1)^n ≤ P ∧ 2*(h+h)+1 ≤ P ∧
       1024 ≤ P ∧ L^24 < L^60 ∧ P^52 < (2:ℕ)^(L^12) := by
  intro h P
  have hL' : 1 < L := by omega
  have hL0 : 0 < L := by omega
  have hp : L^3 ≥ 20 := by
    exact (show 20 ≤ 8^3 by decide).trans (Nat.pow_le_pow_left hL 3)
  have h16 : i * L^4 ≤ L^16 := by
    rw [show (16:ℕ) = 12+4 by rfl, pow_add]
    exact Nat.mul_le_mul_right _ hi
  have h20 : 2*(h+h)+1 ≤ L^20 := by
    have ht : 9 ≤ L^4 := by
      exact (show 9 ≤ 8^4 by decide).trans (Nat.pow_le_pow_left hL 4)
    have hu := Nat.mul_le_mul_left (L^16) ht
    have hv : 1 ≤ L^16 := Nat.one_le_pow _ _ hL0
    rw [show (20:ℕ) = 16+4 by rfl, pow_add]
    dsimp only [h]
    omega
  have hx (j : ℕ) (hj : j ≤ L^4) : (2*(h+h)+1)^j ≤ P := by
    calc
      _ ≤ (L^20)^j := Nat.pow_le_pow_left h20 _
      _ ≤ ((2^L)^20)^j := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ = 2^(L*20*j) := by simp only [pow_mul]
      _ ≤ P := Nat.pow_le_pow_right (by decide) <| calc
        _ ≤ L*L^3*L^4 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hj
        _ = L^8 := by ring
  have h24 : L^20 ≤ L^24 := Nat.pow_le_pow_right hL0 (by decide)
  refine ⟨(show h+h ≤ 2*(h+h)+1 by omega).trans (h20.trans h24),
    hx _ hn, by simpa using hx 1 (Nat.one_le_pow _ _ hL0), ?_,
    Nat.pow_lt_pow_right hL' (by decide), ?_⟩
  · have ht : 10 ≤ L^8 := by
      exact (show 10 ≤ 8^8 by decide).trans (Nat.pow_le_pow_left hL 8)
    exact (show 1024 ≤ 2^10 by decide).trans (Nat.pow_le_pow_right (by decide) ht)
  · unfold P
    rw [← pow_mul, show (12:ℕ) = 8+4 by rfl, pow_add]
    refine Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left ?_ (by positivity))
    exact (show 52 < 8^4 by decide).trans_le (Nat.pow_le_pow_left hL 4)

lemma scale_pigeonhole {V : ℕ → ℝ} {P J q : ℕ} (hq : 0 < q)
    (hP : P^52 < 2^J)
    (hlo : (q:ℝ)^16 ≤ V 0)
    (hhi : V J ≤ (P:ℝ)^52 * (q:ℝ)^16) :
    ∃ i < J, V (i+1) ≤ 2 * V i := by
  by_contra! hh
  have hx : ∀ i ≤ J, (2:ℝ)^i * (q:ℝ)^16 ≤ V i := by
    intro i
    induction i with
    | zero => simpa using fun _ : (0:ℕ) ≤ J => hlo
    | succ i ih =>
      intro hi
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans (hh i hi).le
  have hP' : (P:ℝ)^52 < (2:ℝ)^J := by exact_mod_cast hP
  exact not_lt_of_ge ((hx _ le_rfl).trans hhi) (mul_lt_mul_of_pos_right hP' (by positivity))

structure Kernel (a : Fin 4 → ZMod m) (c : ZMod m) (core support : ZMod m → Prop) where
  K : ZMod m → ℝ
  K₀ : ZMod m → ℝ
  hK : ∀ z, 0 ≤ K z
  hK₀ : ∀ z, 0 ≤ K₀ z
  gram : GramKernel K
  gram₀ : GramKernel K₀
  pos : 0 < volume a c K
  ratio : volume a c K ≤ 2 * volume a c K₀
  hs : ∀ z, K z ≠ 0 → support z
  shift : ∀ t, core t → ∀ z, K₀ z ≤ K (z+t)

lemma kernel_exists {q N L : ℕ} (hL : 8 ≤ L) (hm : m = q*N) (hq : 16 ≤ q)
    (hN : L^60 ≤ N) {a : Fin 4 → ZMod m} (c : ZMod m) (ha : a 0 = 1)
    (hg : GridOK q L (a 1)) (hn : n ≤ L^4) (u : Fin n → ZMod m) :
    Nonempty (Kernel a c (Short q (L^4) u) (Short q (L^24) u)) := by
  let h (i : ℕ) := 1 + i * L^4
  let P : ℕ := 2^(L^8)
  let V (i : ℕ) := volume a c (boxKernel q (h i) u)
  have hq0 : 0 < q := by omega
  have vlo (i : ℕ) : (q:ℝ)^16 ≤ V i :=
    (pow_le_pow_left₀ (Nat.cast_nonneg q)
      (boxKernel_lower q (h := h i) (by unfold h; omega) u) 16).trans (volume_lower _ _ _)
  obtain ⟨h24, hs, hr, hp, hlt, hbig⟩ := scale_arithmetic hL (i := L^12) le_rfl hn
  change h (L^12) + h (L^12) ≤ L^24 at h24
  have hmod : 2*(q*h (L^12)) < m := by
    rw [hm, mul_left_comm 2, two_mul]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h24 (hlt.trans_le hN)) hq0
  have vhi : V (L^12) ≤ (P:ℝ)^52 * (q:ℝ)^16 :=
    boxKernel_v_upper u c ha hg (h24.trans (Nat.pow_le_pow_right (by omega) (by decide)))
      hmod hs hr hp hq0
  obtain ⟨i,hi,hv⟩ := scale_pigeonhole hq0 hbig (vlo 0) vhi
  refine ⟨⟨boxKernel q (h (i+1)) u, boxKernel q (h i) u, boxKernel_nonneg _ _ _,
      boxKernel_nonneg _ _ _, boxKernel_gram _ _ _, boxKernel_gram _ _ _,
      lt_of_lt_of_le (by positivity) (vlo _), hv, ?_, ?_⟩⟩
  · intro z hz
    have hbound : h (i+1)+h (i+1) ≤ L^24 := (scale_arithmetic hL (i := i+1) hi hn).1
    obtain ⟨x,hx,he⟩ := box_of_short (boxKernel_support hz)
    rw [← he]
    exact short_of_box u (box_mono _ hbound hx)
  · intro t ht z
    rw [show h (i+1) = h i + L^4 by simp only [h, add_mul, one_mul, add_assoc]]
    exact boxKernel_shift _ ht z

end GreenNeg.Pair
end

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace GreenNeg.Pair

/- Fourier expansion of the four copies of each coefficient pair. The extra
frequency translates both factors together and leaves the coefficient row
unchanged. Orthogonality gives zero for an avoiding colour class. -/

variable {m : ℕ} [NeZero m]

lemma char_sum {I : Type} (s : Finset I) (f : I → ZMod m) :
    (∏ i ∈ s, ZMod.stdAddChar (f i)) = ZMod.stdAddChar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, AddChar.map_add_eq_mul]

lemma prod_four_sum {I : Type} [Fintype I] (g : Fin 4 → I → ℂ) :
    (∏ j, (∑ x, g j x)^4) =
       ∑ p : Fin 4 → Fin 4 → I, ∏ j, ∏ i, g j (p j i) := by
  have expand (j : Fin 4) : (∑ x, g j x)^4 = ∑ v : Fin 4 → I, ∏ i, g j (v i) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Fintype.prod_sum (κ := fun _ : Fin 4 => I) (fun _ : Fin 4 => g j))
  simp_rw [expand]
  exact Fintype.prod_sum _

lemma orthog_avoiding {I : Type} [Fintype I] (w : I → ℂ) (B : Fin 4 → I → ZMod m)
    (h : ∀ p : Fin 4 → Fin 4 → I, (∀ j i, w (p j i) ≠ 0) →
        (∑ j, ∑ i, B j (p j i)) ≠ 0) :
    (∑ t : ZMod m, ∏ j, (∑ x, w x * ZMod.stdAddChar (t * B j x))^4) = 0 := by
  simp_rw [prod_four_sum (fun j x => w x * ZMod.stdAddChar (_ * B j x))]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp_rw [Finset.prod_mul_distrib, char_sum, ← Finset.mul_sum, orthog]
  by_cases hz : (∏ j, ∏ i, w (p j i)) = 0
  · rw [hz,zero_mul]
  · have hw (j i : Fin 4) : w (p j i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hz j (mem_univ _)) i (mem_univ _)
    rw [ite_eq_right (h p hw),mul_zero]

abbrev Triple (m : ℕ) := ZMod m × ZMod m × ZMod m

def tripleW (K : ZMod m → ℝ) (f : ZMod m → ℂ) (p : Triple m) : ℂ :=
    K p.1 * ((f p.2.1 / (m:ℂ)) * (conj (f p.2.2) / (m:ℂ))) *
       ZMod.stdAddChar (p.1*(p.2.1 - p.2.2))

def tripleB (a c : ZMod m) (p : Triple m) : ZMod m :=
    a * p.2.1 + (c-a) * p.2.2

lemma corr_expand (K : ZMod m → ℝ) (f : ZMod m → ℂ) (a c t : ZMod m) :
    corr K (fun v => FT f (a*t + v)) (fun v => FT f ((a-c)*t + v)) =
      ∑ p : Triple m, tripleW K f p * ZMod.stdAddChar (t * tripleB a c p) := by
  simp only [corr, FT, map_div₀, map_natCast, map_sum, map_mul, char_conj,
    Finset.sum_div, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  dsimp only [tripleW, tripleB]
  rw [mul_assoc _ (ZMod.stdAddChar _) (ZMod.stdAddChar _), ← AddChar.map_add_eq_mul]
  have he : v*(x-y) + t*(a*x + (c-a)*y) =
      (a*t+v)*x + -(((a-c)*t+v)*y) := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

lemma avoid_sum_zero (K : ZMod m → ℝ) (a : Fin 4 → ZMod m) (c : ZMod m)
    (E : ZMod m → Prop) (w : ZMod m → ℝ) (ha : Avoid a c E) :
    (∑ t : ZMod m, ∏ j,
      (corr K (fun v => FT (Normal w E) (a j*t + v))
              (fun v => FT (Normal w E) ((a j-c)*t + v))) ^ 4) = 0 := by
  simp_rw [corr_expand]
  apply orthog_avoiding (tripleW K (Normal w E)) (fun j => tripleB (a j) c)
  intro p hp
  refine ha (fun j i => (p j i).2.1) (fun j i => (p j i).2.2) ?_ ?_
  · intro j i
    by_contra hx
    exact hp j i (by simp [tripleW, Normal, hx])
  · intro j i
    by_contra hy
    exact hp j i (by simp [tripleW, Normal, hy])

end GreenNeg.Pair
end

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Classical
namespace GreenNeg.Pair

/- Compare the complex product in the avoidance identity with its
nonnegative analogue. A small mass controls the whole product. If all masses
are large, the translated L² differences control the error instead. -/

section Comparison
variable {ι : Type} [Fintype ι]

lemma mass_one (Ω : Finset ι) (f : ι → ℂ) (hf : (∑ i, ‖f i‖^2) ≤ 1) : mass Ω f ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans hf

lemma prod_comparison {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i)
    (Ω : Finset ι) (hs : ∀ i, i ∉ Ω → K i = 0)
    (f g : Fin 4 → ι → ℂ)
    (hf : ∀ j, (∑ i, ‖f j i‖ ^ 2) ≤ 1)
    (hg : ∀ j, (∑ i, ‖g j i‖ ^ 2) ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε)
    (halt : (∀ j, ε^4 < mass Ω (f j) ∧ ε^4 < mass Ω (g j)) →
              ∀ j, (∑ i, ‖f j i - g j i‖ ^ 2) ≤ ε^4) :
    ‖(∏ j, corr K (f j) (g j) ^ 4) - (↑(∏ j, upper K (f j) (g j)^4) : ℂ)‖ ≤
      (2*ε^4+32*ε) * ∏ j, energy K (f j) * energy K (g j) := by
  let A (j : Fin 4) := corr K (f j) (g j)^4
  let U (j : Fin 4) := upper K (f j) (g j)^4
  let B (j : Fin 4) := (U j : ℂ)
  let W (j : Fin 4) := energy K (f j) * energy K (g j)
  have hW (j : Fin 4) : 0 ≤ W j := mul_nonneg (energy_nonneg _ _) (energy_nonneg _ _)
  have hA (j : Fin 4) : ‖A j‖ ≤ U j := by
    rw [show A j = corr K (f j) (g j)^4 by rfl, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_corr_le_upper hk _ _) 4
  have hB (j : Fin 4) : ‖B j‖ ≤ U j :=
    le_of_eq (Complex.norm_of_nonneg
      (pow_nonneg (upper_nonneg hk _ _) 4))
  have hU (j : Fin 4) : U j ≤ W j := by
    refine (upper_four K Ω hs (f j) (g j)).trans ?_
    apply mul_le_of_le_one_left (hW j)
    exact (mul_le_of_le_one_left (mass_nonneg Ω _) (mass_one Ω _ (hf j))).trans
      (mass_one Ω _ (hg j))
  have hp : 0 ≤ ∏ j, W j := Finset.prod_nonneg fun j _ => hW _
  rw [Complex.ofReal_prod]
  change ‖(∏ j, A j) - ∏ j, B j‖ ≤ (2*ε^4+32*ε) * ∏ j, W j
  by_cases hx : ∀ j, ε^4 < mass Ω (f j) ∧ ε^4 < mass Ω (g j)
  · have hD (j : Fin 4) : ‖A j - B j‖ ≤ 8 * ε * W j := by
      unfold A B U W
      rw [Complex.ofReal_pow]
      exact corr_pow_err hk _ _ (hf j) (hU j) he (halt hx j)
    refine (prod_err hW (fun j => (hA j).trans (hU j)) (fun j => (hB j).trans (hU j))
      (by positivity) hD univ).trans (mul_le_mul_of_nonneg_right ?_ hp)
    rw [card_univ,Fintype.card_fin]
    norm_num
    nlinarith [sq_nonneg (ε^2)]
  · obtain ⟨j,hj⟩ := not_forall.mp hx
    have hl : U j ≤ ε ^ 4 * W j := by
      refine (upper_four K Ω hs (f j) (g j)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (hW j)
      by_cases h₁ : ε^4 < mass Ω (f j)
      · exact (mul_le_of_le_one_left (mass_nonneg Ω _) (mass_one Ω _ (hf j))).trans
          (le_of_not_gt fun h₂ => hj ⟨h₁,h₂⟩)
      · exact (mul_le_of_le_one_right (mass_nonneg Ω _) (mass_one Ω _ (hg j))).trans
          (le_of_not_gt h₁)
    refine (prod_err_small hA hB hU (by positivity) (mem_univ j) hl).trans
      (mul_le_mul_of_nonneg_right ?_ hp)
    exact le_add_of_nonneg_right (by positivity)

/-- A large portion of the first factor, on which the kernel is large,
also controls the weighted product when the two factors are close. -/
lemma upper_large {K : ι → ℝ} (hk : ∀ i, 0 ≤ K i)
    (f g : ι → ℂ) (Ω : Finset ι) {b ε γ : ℝ} (hb : 0 ≤ b)
    (hΩ : ∀ i ∈ Ω, b ≤ K i) (hm : γ ≤ mass Ω f)
    (hf : (∑ i, ‖f i‖ ^ 2) ≤ 1)
    (hd : (∑ i, ‖f i - g i‖ ^ 2) ≤ ε^4) :
    (γ - ε^2) * b ≤ upper K f g := by
  have hE : (∑ i ∈ Ω, ‖f i‖ * ‖f i-g i‖) ≤ ε^2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (sq_nonneg _) ?_
    refine (Finset.sum_mul_sq_le_sq_mul_sq Ω _ _).trans ?_
    rw [←pow_mul]
    refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mass_one Ω f hf)).trans ?_
    exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans hd
  have hM : γ ≤ (∑ i ∈ Ω, ‖f i‖ * ‖g i‖) + ε^2 := by
    refine hm.trans (le_trans ?_ (add_le_add le_rfl hE))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [pow_two, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith only [norm_sub_norm_le (f i) (g i)]
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hM) hb).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg
      (s := Ω) (f := fun i => K i * (‖f i‖ * ‖g i‖))
      (fun i => mul_nonneg (hk i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hΩ i hi)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma upper_swap (K : ι → ℝ) (f g : ι → ℂ) : upper K f g = upper K g f := by
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm ‖f i‖]

end Comparison

section Large
variable {m : ℕ} [NeZero m]
variable {a : Fin 4 → ZMod m} {c : ZMod m} {core support : ZMod m → Prop}
variable (k : Kernel a c core support)

def shiftF (F : ZMod m → ℂ) (z : ZMod m) : ZMod m → ℂ := fun v => F (z+v)

lemma shift_one {F : ZMod m → ℂ} (hf : (∑ v, ‖F v‖^2) ≤ 1) (z : ZMod m) :
    (∑ v, ‖shiftF F z v‖^2) ≤ 1 := by
  simpa only [Equiv.coe_addLeft, shiftF] using
    (Equiv.sum_comp (Equiv.addLeft z) (fun v => ‖F v‖^2)).trans_le hf

lemma piece_mass (F : ZMod m → ℂ) (P : ZMod m → Prop) :
    Piece F P = mass (univ.filter P) F := by
  simp only [Piece, mass, Finset.sum_filter]

lemma shift_mass (F : ZMod m → ℂ) (z : ZMod m) (P : ZMod m → Prop) :
    Piece F P = mass (univ.filter fun v => P (z+v)) (shiftF F z) := by
  rw [Piece,mass,Finset.sum_filter]
  exact (Equiv.sum_comp (Equiv.addLeft z) (fun v => if P v then ‖F v‖^2 else 0)).symm

lemma Kernel.near (z v : ZMod m) (hv : core (z+v)) : k.K₀ z ≤ k.K v := by
  simpa only [k.gram₀.even,neg_add_cancel_left] using k.shift (z+v) hv (-z)

lemma Kernel.mass_le (F : ZMod m → ℂ) {z : ZMod m} (hz : k.K₀ z ≠ 0) :
    Piece F core ≤ Piece (shiftF F z) support := by
  rw [shift_mass F z, piece_mass]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro v hv
  refine Finset.mem_filter.mpr ⟨mem_univ _, k.hs v ?_⟩
  exact ne_of_gt ((lt_of_le_of_ne (k.hK₀ z) (Ne.symm hz)).trans_le
      (k.near z v (Finset.mem_filter.mp hv).2))

lemma Kernel.shift_lower (F : ZMod m → ℂ) (hf : (∑ v, ‖F v‖^2) ≤ 1)
    {γ ε : ℝ} (hγ : γ ≤ Piece F core)
    {z z' : ZMod m} (hd : (∑ v, ‖shiftF F z v - shiftF F z' v‖^2) ≤ ε^4) :
    (γ - ε^2) * k.K₀ z ≤ upper k.K (shiftF F z) (shiftF F z') := by
  rw [shift_mass F z] at hγ
  exact upper_large k.hK _ _ _ (k.hK₀ z)
    (fun v hv => k.near z v (Finset.mem_filter.mp hv).2) hγ (shift_one hf z) hd

lemma Kernel.shift_lower_four (F : ZMod m → ℂ) (hf : (∑ v, ‖F v‖^2) ≤ 1)
    {γ ε : ℝ} (hγ : γ ≤ Piece F core) (he : ε^2 ≤ γ)
    {z z' : ZMod m} (hd : (∑ v, ‖shiftF F z v - shiftF F z' v‖^2) ≤ ε^4) :
    (γ - ε^2)^4 * (k.K₀ z ^ 2 * k.K₀ z' ^ 2) ≤ upper k.K (shiftF F z) (shiftF F z') ^ 4 := by
  have hd' : (∑ v, ‖shiftF F z' v - shiftF F z v‖^2) ≤ ε^4 := by
    simp_rw [norm_sub_rev (shiftF F z' _) (shiftF F z _)]
    exact hd
  have hz := k.shift_lower F hf hγ hd
  have hz' := k.shift_lower F hf hγ hd'
  rw [upper_swap k.K (shiftF F z')] at hz'
  have h := mul_le_mul hz hz' (mul_nonneg (sub_nonneg.mpr he) (k.hK₀ z'))
    (upper_nonneg k.hK _ _)
  have hh := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr he) (k.hK₀ z))
      (mul_nonneg (sub_nonneg.mpr he) (k.hK₀ z'))) h 2
  calc
    _ = (((γ - ε^2) * k.K₀ z) * ((γ - ε^2) * k.K₀ z'))^2 := by ring
    _ ≤ _ := hh
    _ = _ := by ring

end Large

end GreenNeg.Pair
end
