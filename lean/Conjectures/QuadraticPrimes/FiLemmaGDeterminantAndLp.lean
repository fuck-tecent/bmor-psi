import Mathlib

open scoped nonZeroDivisors
open Finset Matrix

private theorem fiKernel {ι : Type} (F : ι → Fin 5 → ℚ)
    (h : ∀ j : Fin 5 → ι, (Matrix.of fun i => F (j i)).det = 0) :
    ∃ v : Fin 5 → ℤ, v ≠ 0 ∧ ∀ i, ∑ k, F i k * (v k : ℚ) = 0 := by
  classical
  have hs : Submodule.span ℚ (Set.range F) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun he => ?_
    obtain ⟨b, hb, heq, hi⟩ := exists_linearIndependent ℚ (Set.range F)
    let _ :=  hi.finite
    let _ :=  Fintype.ofFinite b
    let B := Module.Basis.mk hi (by simp [heq, he])
    let e : Fin 5 ≃ b := Fintype.equivOfCardEq
      ((Module.finrank_pi ℚ).symm.trans (Module.finrank_eq_card_basis B))
    choose j hj using fun i => show (e i).val ∈ Set.range F from hb (e i).property
    have hl : LinearIndependent ℚ (Matrix.of fun i => F (j i)).row := by
      change LinearIndependent ℚ (fun i => F (j i))
      simp_rw [hj]
      exact hi.comp e e.injective
    have hu := Matrix.linearIndependent_row_iff_isUnit.mp hl
    rw [Matrix.isUnit_iff_isUnit_det, h] at hu
    exact not_isUnit_zero hu
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _ hs
  let b := Pi.basisFun ℚ (Fin 5)
  let u := fun k => f (b k)
  have hF (x : Fin 5 → ℚ) : ∑ k, x k * u k = f x := by
    simpa [b, u] using congrArg f (b.sum_repr x)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) u
  choose v hv using hd
  have hv' (k) : (v k : ℚ) = (d.val : ℚ) * u k := by
    simpa [zsmul_eq_mul] using hv k
  have hd0 : (d.val : ℚ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero d.property)
  refine ⟨v, ?_, fun i => ?_⟩
  · intro e
    apply hf
    refine LinearMap.ext fun x => ?_
    have hu (k) : u k = 0 := by
      apply (mul_eq_zero.mp _).resolve_left hd0
      rw [← hv', e]
      simp
    rw [← hF]
    simp [hu]
  · have hz : f (F i) = 0 := hker (Submodule.subset_span (Set.mem_range_self i))
    simp_rw [hv', mul_left_comm (F i _) (d.val : ℚ), ← Finset.mul_sum, hF, hz, mul_zero]

open Finset Matrix

private theorem fiRel {ι : Type} (x y : ι → ℚ)
    (i j k : ι) (hij : x i ≠ x j) (hik : x i ≠ x k) (hjk : x j ≠ x k)
    (h : ∀ u : Fin 5 → ι, (Matrix.of fun m =>
      ![1,x (u m),x (u m)^2,y (u m),x (u m)*y (u m)]).det = 0) :
    ∃ a b c d e : ℤ, (d ≠ 0 ∨ e ≠ 0) ∧ ∀ m,
      ((d : ℚ)*x m+e)*y m = (a : ℚ)*x m^2 + (b : ℚ)*x m+c := by
  obtain ⟨v,hv,hv'⟩ := fiKernel (fun m => ![1,x m,x m^2,y m,x m*y m]) h
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val_fin_one, one_mul] at hv'
  refine ⟨-v 2,-v 1,-v 0,v 4,v 3, ?_, fun m => ?_⟩
  · by_contra! he
    have ht (m : ι) :
        (v 0 : ℚ) + x m * v 1 + x m ^ 2 * v 2 = 0 := by
      simpa [he.1,he.2] using hv' m
    have hdiff (m n : ι) (hne : x m ≠ x n) :
        (v 1 : ℚ) + (x m + x n) * v 2 = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
      linear_combination ht m - ht n
    have h2 : (v 2 : ℚ) = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hjk)
      linear_combination hdiff i j hij - hdiff i k hik
    have h1 : (v 1 : ℚ) = 0 := by simpa [h2] using hdiff i j hij
    have h0 : (v 0 : ℚ) = 0 := by simpa [h1,h2] using ht i
    apply hv
    funext u
    fin_cases u
    · exact_mod_cast h0
    · exact_mod_cast h1
    · exact_mod_cast h2
    · exact he.2
    · exact he.1
  · push_cast
    linear_combination hv' m

open Finset Matrix

private theorem fiBound (H Δ t l : ℝ) (x y : Fin 5 → ℝ)
    (hx : ∀ i, |x i| ≤ H) (hy : ∀ i, |y i - (t + l*x i)| ≤ Δ) :
    |(Matrix.of fun i => ![1,x i,x i^2,y i,x i*y i]).det| ≤ 120*H^4*Δ^2 := by
  let r := fun i => y i - (t + l*x i)
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i => ![1,x i,x i^2,y i,x i*y i]
  let B := A.updateCol 3 (fun i => A i 3 + (-t) • A i 0)
  let C := B.updateCol 3 (fun i => B i 3 + (-l) • B i 1)
  let D := C.updateCol 4 (fun i => C i 4 + (-t) • C i 1)
  let P := D.updateCol 4 (fun i => D i 4 + (-l) • D i 2)
  have he : (Matrix.of fun i => ![1,x i,x i^2,r i,x i*r i]) = P := by
    ext i j
    fin_cases j <;> norm_num [P,D,C,B,A,r,Matrix.updateCol_apply] <;> ring
  have hd : P.det = A.det := by
    dsimp only [P, D, C, B]
    rw [det_updateCol_add_smul_self _ (by decide), det_updateCol_add_smul_self _ (by decide),
      det_updateCol_add_smul_self _ (by decide), det_updateCol_add_smul_self _ (by decide)]
  change |A.det| ≤ _
  rw [← hd, ← he, det_apply']
  have hp : 0 ≤ H := (abs_nonneg _).trans (hx 0)
  have hq : 0 ≤ Δ := (abs_nonneg _).trans (hy 0)
  have hr : ∀ i, |r i| ≤ Δ := hy
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b :=
      ∑ _ : Equiv.Perm (Fin 5), (1 : ℝ)*H*H^2*Δ*(H*Δ)) ?_ ?_)
  · apply Finset.sum_le_sum
    intro σ _
    have hs : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with a|a <;> norm_num [a]
    rw [abs_mul, hs, one_mul, Fin.prod_univ_five]
    simp only [of_apply, cons_val_zero, cons_val_one, Matrix.cons_val, abs_mul, abs_pow, abs_one]
    gcongr <;> first | exact hx _ | exact hr _
  · rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
    <;> ring_nf <;> exact le_rfl

open Finset Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem fiZero (R : ℝ) (j : Fin 5 → ℕ) (y : Fin 5 → ℚ)
    (hy : ∀ i, ((y i).den : ℝ) ≤ 2*R)
    (ht : (2*R)^5 * |(Matrix.of fun i =>
      ![(1 : ℝ), (j i : ℝ), (j i : ℝ)^2, (y i : ℝ), (j i : ℝ)*(y i : ℝ)]).det| < 1) :
    (Matrix.of fun i =>
      ![(1 : ℝ),(j i : ℝ),(j i : ℝ)^2,(y i : ℝ),(j i : ℝ)*(y i : ℝ)]).det = 0 := by
  let d := fun i => ((y i).den : ℝ)
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i => ![1,j i,(j i : ℝ)^2,y i,(j i : ℝ)*(y i : ℝ)]
  let B : Matrix (Fin 5) (Fin 5) ℤ :=
    Matrix.of fun i => ![(y i).den,(y i).den * (j i : ℤ),(y i).den * (j i : ℤ)^2,
      (y i).num,(j i : ℤ)*(y i).num]
  have hd (i) : 0 < d i := Nat.cast_pos.mpr (y i).den_pos
  have hh (i) : (↑(y i).num : ℝ) = (↑(y i).den : ℝ) * (y i : ℝ) := by
    exact_mod_cast (Rat.den_mul_eq_num (y i)).symm
  have he : (B.det : ℝ) = (∏ i, d i) * A.det := by
    change (Int.castRingHom ℝ) B.det = _
    rw [RingHom.map_det, ← det_mul_column, RingHom.mapMatrix_apply]
    congr 1
    ext i k
    change (↑(B i k) : ℝ) = d i * A i k
    fin_cases k <;> norm_num [B,d,A,hh] <;> ring
  have hl : (∏ i, d i) ≤ (2*R)^5 := by
    simpa using (prod_le_prod₀ (s := univ) (f := d) (g := fun _ => 2*R)
      (fun i _ => (hd i).le) (fun i _ => hy i))
  have hp : 0 < ∏ i, d i := prod_pos fun i _ => hd i
  have hb : B.det = 0 := by
    by_contra hn
    have hz : (1 : ℝ) ≤ |(B.det : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [he, abs_mul, abs_of_pos hp] at hz
    exact ht.not_ge (hz.trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _)))
  rw [hb, Int.cast_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hp.ne'

open Finset Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem fiPart0 : (∀ (H : ℕ) (R Δ t l : ℝ) (j : Fin 5 → ℕ) (y : Fin 5 → ℚ),
  (∀ i, j i ≤ H ∧ |(y i : ℝ) - (t + l*j i)| ≤ Δ ∧ ((y i).den : ℝ) ≤ 2*R) →
  let A : Matrix (Fin 5) (Fin 5) ℝ := fun i =>
    ![1, (j i : ℝ), (j i : ℝ)^2, (y i : ℝ), (j i : ℝ)*(y i : ℝ)]
  |A.det| ≤ 120*(H : ℝ)^4*Δ^2 ∧
  (120*(2*R)^5*(H : ℝ)^4*Δ^2 < 1 → A.det = 0 ∧ (Function.Injective j →
    ∃ a b c d e : ℤ, (d ≠ 0 ∨ e ≠ 0) ∧ ∀ i,
      ((d : ℚ)*j i+e)*y i = (a : ℚ)*j i^2 + (b : ℚ)*j i+c))) := by
  intro H R Δ t l j y h
  dsimp only
  have hb := fiBound H Δ t l (fun i => (j i : ℝ)) (fun i => (y i : ℝ))
    (fun i => by simpa using (h i).1) (fun i => (h i).2.1)
  refine ⟨hb, fun ht => ?_⟩
  have hr : 0 < 2*R := lt_of_lt_of_le (Nat.cast_pos.mpr (y 0).den_pos) (h 0).2.2
  have h0 := fiZero R j y (fun i => (h i).2.2)
    ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2*R)^5)).trans_lt
      (by convert ht using 1 <;> ring))
  refine ⟨h0, fun hj => ?_⟩
  let M : Matrix (Fin 5) (Fin 5) ℚ :=
    Matrix.of fun i => ![1,(j i : ℚ),(j i : ℚ)^2,y i,(j i : ℚ)*y i]
  have hd : M.det = 0 := by
    apply Rat.cast_injective (α := ℝ)
    change (Rat.castHom ℝ) M.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Rat.cast_zero]
    convert h0 using 2
    ext i k
    fin_cases k <;> norm_num [M]
  obtain ⟨v,hv,hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hin (i k : Fin 5) (hne : i ≠ k) : (j i : ℚ) ≠ j k :=
    fun e => hne (hj (Nat.cast_injective e))
  apply fiRel (fun i => (j i : ℚ)) y 0 1 2 (hin _ _ (by decide)) (hin _ _ (by decide))
    (hin _ _ (by decide))
  intro u
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,hv,?_⟩
  funext i
  exact congrFun hv' (u i)

open Finset Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem fiPart1 : (∀ (S : Finset ℤ) (y : ℤ → ℚ), 3 ≤ S.card →
  (∀ j : Fin 5 → ℤ, (∀ i, j i ∈ S) →
    (Matrix.det (fun i : Fin 5 => ![1, (j i : ℚ), (j i : ℚ)^2, y (j i), (j i : ℚ)*y (j i)] :
      Matrix (Fin 5) (Fin 5) ℚ)) = 0) →
  ∃ a b c d e : ℤ, (d ≠ 0 ∨ e ≠ 0) ∧ ∀ i ∈ S,
    ((d : ℚ)*i+e)*y i = (a : ℚ)*i^2 + (b : ℚ)*i+c) := by
  intro S y hS h
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hS
  obtain ⟨a,b,c,d,e,hne,hrel⟩ := fiRel (fun u : S => ((u.val : ℤ) : ℚ))
    (fun u => y u.val) ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
    (Int.cast_injective.ne hij) (Int.cast_injective.ne hik) (Int.cast_injective.ne hjk)
    (fun u => h (fun t => (u t).val) (fun t => (u t).property))
  exact ⟨a,b,c,d,e,hne,fun t ht => hrel ⟨t,ht⟩⟩

private theorem fiVand (g x y z a b c : ℤ)
    (hx : g ∣ a*x^2+b*x+c) (hy : g ∣ a*y^2+b*y+c) (hz : g ∣ a*z^2+b*z+c) :
    g ∣ a*((y-x)*(z-x)*(z-y)) ∧ g ∣ b*((y-x)*(z-x)*(z-y)) ∧
    g ∣ c*((y-x)*(z-x)*(z-y)) := by
  have aux (p q r : ℤ) :
      g ∣ (a*x^2+b*x+c)*p + (a*y^2+b*y+c)*q + (a*z^2+b*z+c)*r :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _))
      (dvd_mul_of_dvd_left hz _)
  refine ⟨?_, ?_, ?_⟩
  · convert aux (z-y) (x-z) (y-x) using 1
    ring
  · convert aux (y^2-z^2) (z^2-x^2) (x^2-y^2) using 1
    ring
  · convert aux (y*z*(z-y)) (z*x*(x-z)) (x*y*(y-x)) using 1
    ring

open Finset Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem fiPart2 : (∀ a b c d e g x y z : ℤ,
  (∃ A B C D E : ℤ, A*a+B*b+C*c+D*d+E*e = 1) →
  (∀ i ∈ ({x,y,z} : Finset ℤ), g ∣ a*i^2+b*i+c ∧ g ∣ d*i+e) →
  g ∣ (y-x)*(z-x)*(z-y)) := by
  rintro a b c d e g x y z ⟨A,B,C,D,E,h⟩ hl
  obtain ⟨hx,hx'⟩ := hl x (by simp)
  obtain ⟨hy,hy'⟩ := hl y (by simp)
  obtain ⟨hz,hz'⟩ := hl z (by simp)
  obtain ⟨ha,hb,hc⟩ := fiVand g x y z a b c hx hy hz
  obtain ⟨_,hd,he⟩ := fiVand g x y z 0 d e (by simpa using hx') (by simpa using hy') (by simpa using hz')
  let T := (y-x)*(z-x)*(z-y)
  change g ∣ T
  rw [← one_mul T, ← h, add_mul, add_mul, add_mul, add_mul,
    mul_assoc A, mul_assoc B, mul_assoc C, mul_assoc D, mul_assoc E]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right ha _)
    (dvd_mul_of_dvd_right hb _)) (dvd_mul_of_dvd_right hc _)) (dvd_mul_of_dvd_right hd _))
    (dvd_mul_of_dvd_right he _)

open Finset Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem fiPart4 : (∀ (p : ℕ) [Fact p.Prime] (s x y a b : ZMod p), 2 < p → s ≠ 0 → (a ≠ 0 ∨ b ≠ 0) →
   (a^2+b^2 ≠ 0 ∨ 2*(x*a+y*b) ≠ 0 ∨ x^2+y^2 ≠ s) ∧
   (Finset.univ.filter (fun n : ZMod p => (x+n*a)^2+(y+n*b)^2 = s)).card ≤ 2) := by
  intro p hp s x y a b hp2 hs hab
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : (↑(2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp2
    exact_mod_cast h
  have hn : a^2+b^2 ≠ 0 ∨ 2*(x*a+y*b) ≠ 0 ∨ x^2+y^2 ≠ s := by
    by_contra! h
    obtain ⟨hA,hB,hC⟩ := h
    have hz := (mul_eq_zero.mp hB).resolve_left h2
    have he : x*b-y*a = 0 := by
      apply sq_eq_zero_iff.mp
      linear_combination (x^2+y^2)*hA - (x*a+y*b)*hz
    apply hs
    rcases hab with ha|hb
    · apply (mul_eq_zero.mp _).resolve_right ha
      linear_combination x*hz - y*he - a*hC
    · apply (mul_eq_zero.mp _).resolve_right hb
      linear_combination y*hz + x*he - b*hC
  refine ⟨hn, ?_⟩
  by_contra! hh
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hh
  simp only [mem_filter, mem_univ, true_and] at hi hj hk
  have hA : a^2+b^2 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hij) (sub_ne_zero.mpr hik)) (sub_ne_zero.mpr hjk))
    linear_combination (j-k)*hi+(k-i)*hj+(i-j)*hk
  have hB : 2*(x*a+y*b) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hij)
    linear_combination hi - hj - (i^2-j^2)*hA
  exact hn.elim (fun u => u hA) (fun u => u.elim (fun w => w hB) (fun w => w
    (by linear_combination hi - i^2*hA - i*hB)))

open Finset Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem fiPart5 : (∀ δ : ℝ, 11/3 ≤ max (7/2+2*δ) (4-4*δ) ∧
  (max (7/2+2*δ) (4-4*δ) = 11/3 ↔ δ = 1/12)) := by
  intro δ
  rcases le_total (7/2+2*δ) (4-4*δ) with h|h
  · rw [max_eq_right h]
    exact ⟨by linarith, by constructor <;> intro <;> linarith⟩
  · rw [max_eq_left h]
    exact ⟨by linarith, by constructor <;> intro <;> linarith⟩

open Finset Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem fiPart6 : (let A := fun t a b : ℝ => 0 ≤ t ∧ 0 ≤ a ∧ 0 ≤ b ∧ 3*t+a+b ≤ 1 ∧
    t-a ≤ -1/2 ∧ 4*t ≤ a ∧ 8*t ≤ 1
 let B := fun (r : ℝ → ℝ → Prop) (t a b s : ℝ) =>
    r 0 t ∧ r 0 a ∧ r 0 b ∧ r 0 s ∧ r (t-a-s) (-1/2) ∧ r (3*t+a+b) 1 ∧
    r (t-s) (1/8) ∧ r (3*t/2+s) (1/4)
 A (1/8) (5/8) 0 ∧ (∀ t a b, A t a b → t ≤ 1/8) ∧
 B (· ≤ ·) (3/22) (13/22) 0 (1/22) ∧ (∀ t a b s, B (· ≤ ·) t a b s → t ≤ 3/22) ∧
 B (· < ·) (13/100) (59/100) (1/100) (1/20)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · exact fun _ _ _ h => by linarith [h.2.2.2.2.2.2]
  · norm_num
  · rintro t a b s ⟨_,_,hb,_,h₁,h₂,_,h₃⟩
    linarith
  · norm_num

private theorem fiDir (x y : ℤ) (i j : Fin 5) (hne : i ≠ j)
    (d : ℕ) (hi : (d : ℤ) ∣ ![x,y,x+y,x+2*y,x+3*y] i)
    (hj : (d : ℤ) ∣ ![x,y,x+y,x+2*y,x+3*y] j) :
    d ∣ 6 * Int.gcd x y := by
  let a : Fin 5 → ℤ := ![1,0,1,1,1]
  let b : Fin 5 → ℤ := ![0,1,1,2,3]
  have hm (k : Fin 5) : ![x,y,x+y,x+2*y,x+3*y] k = a k*x+b k*y := by
    fin_cases k <;> norm_num [a,b]
  have hs : ∀ r s, r ≠ s → (a r*b s-a s*b r) ∣ (6 : ℤ) := by decide
  rw [hm] at hi hj
  have hx : (d : ℤ) ∣ 6*x := by
    refine dvd_trans ?_ (mul_dvd_mul_right (hs i j hne) x)
    convert dvd_sub (dvd_mul_of_dvd_left hi (b j)) (dvd_mul_of_dvd_left hj (b i)) using 1
    ring
  have hy : (d : ℤ) ∣ 6*y := by
    refine dvd_trans ?_ (mul_dvd_mul_right (hs i j hne) y)
    convert dvd_sub (dvd_mul_of_dvd_left hj (a i)) (dvd_mul_of_dvd_left hi (a j)) using 1
    ring
  rw [Int.gcd_eq_natAbs, ← Nat.gcd_mul_left]
  apply Nat.dvd_gcd
  · simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hx
  · simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hy

open Finset

private theorem fiDvd (u : ℕ) (hu : 0 < u) (d : Fin 4 → ℕ) (hd : ∀ i, d i ∣ u)
    (hp : ∀ i j, i ≠ j → Nat.gcd (d i) (d j) ∣ Nat.gcd u 6) :
    (u / Nat.gcd u 6)^3 ∣ ∏ i, (u / d i) := by
  have hg := Nat.gcd_dvd_left u 6
  have hg0 := Nat.gcd_ne_zero_left (n := 6) hu.ne'
  have h0 : ∀ i, d i ≠ 0 := fun i => (Nat.pos_of_dvd_of_pos (hd i) hu).ne'
  have hq (v : ℕ) (hv : v ∣ u) : u / v ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hu hv) (Nat.pos_of_dvd_of_pos hv hu)).ne'
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 3 (hq _ hg))
    (prod_ne_zero_iff.mpr fun i _ => hq _ (hd i)), Nat.factorization_pow,
    Nat.factorization_div hg, Nat.factorization_prod (fun i _ => hq _ (hd i)), Fin.sum_univ_four]
  intro p
  have aux (i j : Fin 4) (hn : i ≠ j) :
      (d i).factorization p ≤ (Nat.gcd u 6).factorization p ∨
      (d j).factorization p ≤ (Nat.gcd u 6).factorization p := by
    have h := (Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left (h0 i)) hg0).mpr (hp i j hn) p
    rw [Nat.factorization_gcd (h0 i) (h0 j), Finsupp.inf_apply, inf_le_iff] at h
    exact h
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, Nat.factorization_div (hd _),
    Finsupp.tsub_apply]
  have ha := aux 0 1 (by decide)
  have hb := aux 0 2 (by decide)
  have hc := aux 0 3 (by decide)
  have he := aux 1 2 (by decide)
  have hf := aux 1 3 (by decide)
  have hh := aux 2 3 (by decide)
  omega

open Finset Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem fiPart3 : (∀ (u : ℕ) (x y : ℤ) (s : Fin 4 → Fin 5),
  1 ≤ u → Nat.gcd u (Int.gcd x y) = 1 → Function.Injective s →
  let v := ![x,y,x+y,x+2*y,x+3*y]
  let m := fun i => u / Nat.gcd u (v (s i)).natAbs
  (u / Nat.gcd u 6)^3 ∣ (∏ i, m i) ∧
  (Antitone m → u^3 ≤ (6*m 1)^3*m 0 ∧ u^3 ≤ 6^3*m 0^4)) := by
  intro u x y s hu hc hs
  let v := ![x,y,x+y,x+2*y,x+3*y]
  let d := fun i => Nat.gcd u (v (s i)).natAbs
  let m := fun i => u / d i
  have hd (i) : d i ∣ u := Nat.gcd_dvd_left _ _
  have hm (i) : 0 < m i := Nat.div_pos (Nat.le_of_dvd hu (hd i))
    (Nat.pos_of_dvd_of_pos (hd i) hu)
  have hp (i j) (hne : i ≠ j) : Nat.gcd (d i) (d j) ∣ Nat.gcd u 6 := by
    have hl := Nat.gcd_dvd_left (d i) (d j)
    have hr := Nat.gcd_dvd_right (d i) (d j)
    have hg := hl.trans (hd i)
    apply Nat.dvd_gcd hg
    refine (Nat.Coprime.of_dvd_left hg (show Nat.Coprime u (Int.gcd x y) from hc)).dvd_of_dvd_mul_right ?_
    exact fiDir x y (s i) (s j) (hs.ne hne) _
      (Int.natCast_dvd.mpr (hl.trans (Nat.gcd_dvd_right _ _)))
      (Int.natCast_dvd.mpr (hr.trans (Nat.gcd_dvd_right _ _)))
  have hdiv := fiDvd u hu d hd hp
  refine ⟨hdiv, fun h => ?_⟩
  change Antitone m at h
  have hb : u^3 ≤ 6^3 * ∏ i, m i := by
    calc
      _ = ((u / Nat.gcd u 6) * Nat.gcd u 6)^3 := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      _ = Nat.gcd u 6 ^ 3 * (u / Nat.gcd u 6)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.gcd_le_right _ (by decide)) 3)
        (Nat.le_of_dvd (prod_pos fun i _ => hm i) hdiv)
  have hz : u^3 ≤ (6*m 1)^3*m 0 := by
    rw [Fin.prod_univ_four] at hb
    calc
      _ ≤ _ := hb
      _ ≤ 6^3 * (m 0 * m 1 * m 1 * m 1) := by
        gcongr <;> exact h (by decide)
      _ = _ := by ring
  refine ⟨hz, hz.trans ?_⟩
  calc
    (6*m 1)^3*m 0 ≤ (6*m 0)^3*m 0 := by gcongr; exact h (by decide)
    _ = 6^3*m 0^4 := by ring

theorem Conjectures.QuadraticPrimes.FiLemmaGDeterminantAndLp : ((∀ (H : ℕ) (R Δ t l : ℝ) (j : Fin 5 → ℕ) (y : Fin 5 → ℚ),
  (∀ i, j i ≤ H ∧ |(y i : ℝ) - (t + l*j i)| ≤ Δ ∧ ((y i).den : ℝ) ≤ 2*R) →
  let A : Matrix (Fin 5) (Fin 5) ℝ := fun i =>
    ![1, (j i : ℝ), (j i : ℝ)^2, (y i : ℝ), (j i : ℝ)*(y i : ℝ)]
  |A.det| ≤ 120*(H : ℝ)^4*Δ^2 ∧
  (120*(2*R)^5*(H : ℝ)^4*Δ^2 < 1 → A.det = 0 ∧ (Function.Injective j →
    ∃ a b c d e : ℤ, (d ≠ 0 ∨ e ≠ 0) ∧ ∀ i,
      ((d : ℚ)*j i+e)*y i = (a : ℚ)*j i^2 + (b : ℚ)*j i+c))) ∧
(∀ (S : Finset ℤ) (y : ℤ → ℚ), 3 ≤ S.card →
  (∀ j : Fin 5 → ℤ, (∀ i, j i ∈ S) →
    (Matrix.det (fun i : Fin 5 => ![1, (j i : ℚ), (j i : ℚ)^2, y (j i), (j i : ℚ)*y (j i)] :
      Matrix (Fin 5) (Fin 5) ℚ)) = 0) →
  ∃ a b c d e : ℤ, (d ≠ 0 ∨ e ≠ 0) ∧ ∀ i ∈ S,
    ((d : ℚ)*i+e)*y i = (a : ℚ)*i^2 + (b : ℚ)*i+c) ∧
(∀ a b c d e g x y z : ℤ,
  (∃ A B C D E : ℤ, A*a+B*b+C*c+D*d+E*e = 1) →
  (∀ i ∈ ({x,y,z} : Finset ℤ), g ∣ a*i^2+b*i+c ∧ g ∣ d*i+e) →
  g ∣ (y-x)*(z-x)*(z-y)) ∧
(∀ (u : ℕ) (x y : ℤ) (s : Fin 4 → Fin 5),
  1 ≤ u → Nat.gcd u (Int.gcd x y) = 1 → Function.Injective s →
  let v := ![x,y,x+y,x+2*y,x+3*y]
  let m := fun i => u / Nat.gcd u (v (s i)).natAbs
  (u / Nat.gcd u 6)^3 ∣ (∏ i, m i) ∧
  (Antitone m → u^3 ≤ (6*m 1)^3*m 0 ∧ u^3 ≤ 6^3*m 0^4)) ∧
(∀ (p : ℕ) [Fact p.Prime] (s x y a b : ZMod p), 2 < p → s ≠ 0 → (a ≠ 0 ∨ b ≠ 0) →
   (a^2+b^2 ≠ 0 ∨ 2*(x*a+y*b) ≠ 0 ∨ x^2+y^2 ≠ s) ∧
   (Finset.univ.filter (fun n : ZMod p => (x+n*a)^2+(y+n*b)^2 = s)).card ≤ 2) ∧
(∀ δ : ℝ, 11/3 ≤ max (7/2+2*δ) (4-4*δ) ∧
  (max (7/2+2*δ) (4-4*δ) = 11/3 ↔ δ = 1/12)) ∧
(let A := fun t a b : ℝ => 0 ≤ t ∧ 0 ≤ a ∧ 0 ≤ b ∧ 3*t+a+b ≤ 1 ∧
    t-a ≤ -1/2 ∧ 4*t ≤ a ∧ 8*t ≤ 1
 let B := fun (r : ℝ → ℝ → Prop) (t a b s : ℝ) =>
    r 0 t ∧ r 0 a ∧ r 0 b ∧ r 0 s ∧ r (t-a-s) (-1/2) ∧ r (3*t+a+b) 1 ∧
    r (t-s) (1/8) ∧ r (3*t/2+s) (1/4)
 A (1/8) (5/8) 0 ∧ (∀ t a b, A t a b → t ≤ 1/8) ∧
 B (· ≤ ·) (3/22) (13/22) 0 (1/22) ∧ (∀ t a b s, B (· ≤ ·) t a b s → t ≤ 3/22) ∧
 B (· < ·) (13/100) (59/100) (1/100) (1/20))) := by
  exact ⟨fiPart0, fiPart1, fiPart2, fiPart3, fiPart4, fiPart5, fiPart6⟩
