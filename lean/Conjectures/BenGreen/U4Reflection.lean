import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped ComplexConjugate
namespace Reflection
noncomputable section
variable {p n : ℕ} [Fact p.Prime]

abbrev V (p n : ℕ) := Fin n → ZMod p

def chi (z x : V p n) : ℂ := ZMod.stdAddChar (∑ i, z i * x i)
lemma chi_norm (z x : V p n) : ‖chi z x‖ = 1 := by
  simp [chi,ZMod.stdAddChar_apply]
lemma chi_plus (z x y : V p n) : chi z (x+y) = chi z x * chi z y := by
  simp only [chi,Pi.add_apply,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]
lemma chi_sub (z x y : V p n) : chi z (x-y) = chi z x * conj (chi z y) := by
  rw [← Complex.inv_eq_conj (chi_norm z y)]
  simp only [chi,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv]
lemma orth (x : V p n) :
    (∑ z, chi z x) = if x = 0 then (p:ℂ)^n else 0 := by
  split
  · subst x
    simp [chi,AddChar.map_zero_eq_one,ZMod.card]
  · rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    let u : V p n := Pi.single i 1
    have hu : chi u x ≠ 1 := by
      unfold chi
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
      apply ZMod.injective_stdAddChar.ne
      simpa [u,Pi.single_apply,ite_mul] using hi
    have he : (∑ z, chi z x) * chi u x = ∑ z, chi z x := by
      rw [sum_mul,← Equiv.sum_comp (Equiv.addRight u) (fun z => chi z x)]
      exact sum_congr rfl fun z _ => by
        change chi z x * chi u x = chi (z+u) x
        simp only [chi,Pi.add_apply,add_mul,sum_add_distrib,AddChar.map_add_eq_mul]
    exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,he,sub_self] :
      (∑ z, chi z x) * (chi u x-1) = 0)).resolve_right (sub_ne_zero.mpr hu)


abbrev P (p n : ℕ) := V p n × V p n
abbrev M (p n : ℕ) := Matrix (V p n) (V p n) ℂ

def R (z : P p n) : M p n := Matrix.of (fun i j =>
  if j = 2 • z.1 - i then ZMod.stdAddChar (2 * ∑ k, z.2 k * (i - z.1) k) else 0)

lemma two_ne (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  rw [ne_eq,← Nat.cast_ofNat,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma dbl_inj (hp : 5 ≤ p) : Function.Injective (fun x : V p n => x+x) := by
  intro a b he
  funext i
  have h := congrFun he i
  simp only [Pi.add_apply,← two_mul] at h
  exact mul_left_cancel₀ (two_ne hp) h

lemma entry (z : P p n) (i j : V p n) :
    R z i j = if j = z.1 + z.1 - i then chi z.2 (i-j) else 0 := by
  rw [R,Matrix.of_apply,two_nsmul]
  split
  · rename_i h
    subst j
    rw [chi,mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  · rfl

lemma herm (z : P p n) (i j : V p n) : R z j i = conj (R z i j) := by
  simp only [entry,show i = z.1 + z.1 - j ↔ j = z.1 + z.1 - i from eq_sub_iff_add_eq.trans
    (by rw [add_comm,eq_sub_iff_add_eq])]
  split
  · rw [chi_sub,chi_sub,map_mul,starRingEnd_self_apply,mul_comm]
  · rw [map_zero]

lemma rowmul (z : P p n) (A : M p n) (i j : V p n) :
    (R z * A) i j = chi z.2 (i-(z.1+z.1-i)) * A (z.1+z.1-i) j := by
  simp [Matrix.mul_apply,entry,ite_mul]

lemma trace_pair (hp : 5 ≤ p) (x y : P p n) :
    Matrix.trace (R x * R y) = if x = y then (p:ℂ)^n else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,rowmul,entry]
  have he (i : V p n) : i = y.1 + y.1 - (x.1+x.1-i) ↔ x.1 = y.1 := by
    rw [eq_sub_iff_add_eq,show i+(x.1+x.1-i) = x.1+x.1 by abel]
    exact (dbl_inj hp).eq_iff
  simp only [he]
  by_cases ha : x.1 = y.1
  · simp only [ha,ite_true]
    have h (i : V p n) :
        chi x.2 (i-(y.1+y.1-i)) * chi y.2 (y.1+y.1-i-i) =
        chi (i-y.1) ((x.2-y.2)+(x.2-y.2)) := by
      simp only [chi,← AddChar.map_add_eq_mul,← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      simp only [Pi.sub_apply,Pi.add_apply]
      ring
    simp only [h]
    refine (Equiv.sum_comp (Equiv.subRight y.1) (fun i => chi i ((x.2-y.2)+(x.2-y.2)))).trans ?_
    rw [orth]
    have hh : x.2 - y.2 + (x.2 - y.2) = 0 ↔ x = y := by
      constructor
      · intro hd
        have hz : x.2-y.2 = 0 := dbl_inj hp (by simpa using hd)
        exact Prod.ext ha (sub_eq_zero.mp hz)
      · rintro rfl
        simp
    simp only [hh]
  · have hn : x ≠ y := fun he => ha (he ▸ rfl)
    simp [ha,hn]

def U (p n : ℕ) [Fact p.Prime] : Matrix (P p n) (P p n) ℂ :=
  Matrix.of fun z q => R z q.1 q.2

def W (p n : ℕ) [Fact p.Prime] : Matrix (P p n) (P p n) ℂ :=
  Matrix.of fun q z => R z q.2 q.1

lemma dual (hp : 5 ≤ p) :
    W p n * U p n = (p:ℂ)^n • (1 : Matrix (P p n) (P p n) ℂ) := by
  have h0 : 0 < p := by omega
  have hn : (p:ℂ)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr h0.ne')
  have h : U p n * W p n = (p:ℂ)^n • (1 : Matrix (P p n) (P p n) ℂ) := by
    ext x y
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero,
      ← trace_pair hp,Matrix.mul_apply,Fintype.sum_prod_type]
    rfl
  have h' : U p n * (((p:ℂ)^n)⁻¹ • W p n) = 1 := by
    rw [Matrix.mul_smul,h,inv_smul_smul₀ hn]
  have hu := mul_eq_one_comm.mp h'
  rw [Matrix.smul_mul] at hu
  rw [← hu,smul_inv_smul₀ hn]

lemma kernel (hp : 5 ≤ p) (q t : P p n) :
    ∑ z : P p n, conj (R z q.1 q.2) * R z t.1 t.2 =
      if q = t then (p:ℂ)^n else 0 := by
  simp only [← herm]
  change (W p n * U p n) q t = _
  rw [dual hp,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]

def transform (f : P p n → ℂ) (z : P p n) := ∑ q : P p n, R z q.1 q.2 * f q

lemma inverse (hp : 5 ≤ p) (f : P p n → ℂ) (q : P p n) :
    ∑ z, conj (R z q.1 q.2) * transform f z = (p:ℂ)^n * f q := by
  simp only [transform,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,kernel hp,ite_mul,zero_mul]
  simp

lemma parseval (hp : 5 ≤ p) (f : P p n → ℂ) :
    ∑ z, ‖transform f z‖^2 = (p:ℝ)^n * ∑ q, ‖f q‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  have hc (z) : conj (transform f z) = ∑ q, conj (f q) * conj (R z q.1 q.2) := by
    simp only [transform,map_sum,map_mul]
    exact sum_congr rfl fun q _ => mul_comm _ _
  simp only [hc,sum_mul,mul_assoc]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum,inverse hp]
  ring

def coef (z : P p n) (A : M p n) := Matrix.trace (R z * A)
def energy (A : M p n) := ∑ i, ∑ j, ‖A i j‖^2

lemma coef_eq (z : P p n) (A : M p n) :
    coef z A = transform (fun q => A q.2 q.1) z := by
  rw [transform,Fintype.sum_prod_type]
  rfl

lemma coef_energy (hp : 5 ≤ p) (A : M p n) :
    (∑ z, ‖coef z A‖^2) = (p:ℝ)^n * energy A := by
  simp only [coef_eq,parseval hp,Fintype.sum_prod_type,energy]
  rw [sum_comm]

lemma recon (hp : 5 ≤ p) (A : M p n) :
    (∑ z : P p n, coef z A • R z) = (p:ℂ)^n • A := by
  ext i j
  rw [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Eq.trans ?_ (inverse hp (fun q => A q.2 q.1) (j,i))
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,coef_eq,mul_comm,← herm]

lemma total (hp : 5 ≤ p) (A : M p n) :
    ∑ z : P p n, energy (A * R z * A) = (p:ℝ)^n * (energy A)^2 := by
  have h (i j : V p n) : (∑ z : P p n, ‖(A * R z * A) i j‖^2) =
      (p:ℝ)^n * ((∑ k, ‖A i k‖^2)*(∑ l, ‖A l j‖^2)) := by
    let f := fun q : P p n => A i q.1 * A q.2 j
    have he (z : P p n) : (A * R z * A) i j = transform f z := by
      rw [Matrix.mul_assoc,Matrix.mul_apply,transform,Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply,mul_sum]
      exact sum_congr rfl fun l _ => by unfold f; ring
    simp only [he,parseval hp,Fintype.sum_prod_type,f,norm_mul,mul_pow,← mul_sum,← sum_mul]
  unfold energy
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (P p n))) (t := (univ : Finset (V p n)))]
  simp only [h,← mul_sum,← sum_mul]
  rw [sq]
  congr 2
  exact sum_comm

def flip (z : P p n) (i : V p n) := z.1 + z.1 - i

def arg (z : P p n) (i : V p n) := ∑ k, z.2 k * (i - flip z i) k

lemma triple (a b c : P p n) :
    ∃ w : ℂ, R a * R b * R c = w • R (a-b+c) := by
  let g := fun i : V p n => arg a i + arg b (flip a i) + arg c (flip b (flip a i))
  have h (i : V p n) : g i = (g 0 - arg (a-b+c) 0) + arg (a-b+c) i := by
    simp only [g,arg,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [flip,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub]
    ring
  refine ⟨ZMod.stdAddChar (g 0 - arg (a-b+c) 0),?_⟩
  ext i j
  rw [Matrix.mul_assoc,rowmul,rowmul,entry,Matrix.smul_apply,smul_eq_mul,entry]
  have hv : flip c (flip b (flip a i)) = flip (a-b+c) i := by
    simp only [flip,Prod.fst_add,Prod.fst_sub]
    abel
  change ZMod.stdAddChar (arg a i) * (ZMod.stdAddChar (arg b (flip a i)) *
    (if j = flip c (flip b (flip a i)) then chi c.2 (flip b (flip a i) - j) else 0)) =
    _ * (if j = flip (a-b+c) i then chi (a-b+c).2 (i-j) else 0)
  rw [hv]
  split
  · rename_i hj
    subst j
    conv => lhs; arg 2; arg 2; rw [← hv]
    change ZMod.stdAddChar (arg a i) * (ZMod.stdAddChar (arg b (flip a i)) *
      ZMod.stdAddChar (arg c (flip b (flip a i)))) =
      _ * ZMod.stdAddChar (arg (a-b+c) i)
    rw [← mul_assoc,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    exact congrArg _ (h i)
  · simp

def blend (S : Finset (P p n)) (a : P p n → ℝ) : M p n :=
  ((p:ℂ)^n)⁻¹ • ∑ z ∈ S, (a z:ℂ) • R z

lemma blend_energy (hp : 5 ≤ p) (S : Finset (P p n)) (hs : (S.card:ℝ) ≤ (p:ℝ)^n)
    (a : P p n → ℝ) (ha : ∀ z ∈ S, |a z| ≤ 1) : energy (blend S a) ≤ 1 := by
  have hp0 : 0 < p := by omega
  have hn : (p:ℂ)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp0.ne')
  have h (y : P p n) : coef y (blend S a) = if y ∈ S then (a y:ℂ) else 0 := by
    simp only [blend,coef,Matrix.mul_smul,Matrix.mul_sum,Matrix.trace_smul,Matrix.trace_sum,
      smul_eq_mul,trace_pair hp,mul_ite,mul_zero]
    rw [sum_ite_eq]
    split
    · rw [mul_comm (a y : ℂ),← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    · exact mul_zero _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)^n)
  rw [← coef_energy hp,mul_one]
  calc
    _ ≤ ∑ y : P p n, if y ∈ S then (1:ℝ) else 0 := by
      refine sum_le_sum fun y _ => ?_
      rw [h]
      split
      · rename_i hy
        rw [Complex.norm_real,Real.norm_eq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (ha y hy) 2
      · simp
    _ ≤ _ := by simpa using hs

def support (S : Finset (P p n)) (x : P p n) :=
  ((S ×ˢ S).image (fun z => z.1+z.2)).image (fun q => q-x)

lemma supported (hp : 5 ≤ p) (S : Finset (P p n)) (a : P p n → ℝ)
    (x y : P p n) (hy : y ∉ support S x) :
    coef y (blend S a * R x * blend S a) = 0 := by
  have ht (u : P p n) (hu : u ∈ S) (v : P p n) (hv : v ∈ S) :
      Matrix.trace (R y * (R u * R x * R v)) = 0 := by
    have hn : y ≠ u-x+v := by
      rintro rfl
      apply hy
      refine mem_image.mpr ⟨u+v,mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩,?_⟩
      abel
    obtain ⟨w,hw⟩ := triple u x v
    rw [hw,Matrix.mul_smul,Matrix.trace_smul,trace_pair hp,ite_eq_right hn,smul_zero]
  simp only [coef,blend,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.trace_smul,Matrix.trace_sum]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun v hv => ?_)
  refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (sum_eq_zero fun u hu => ?_))
  rw [ht u hu v hv,smul_zero]

lemma pairing (hp : 5 ≤ p) (x : P p n) (A Z : M p n) :
    (p:ℂ)^n * coef x (A*Z*A) =
      ∑ y : P p n, coef y (A*R x*A) * coef y Z := by
  have he : coef x (A*Z*A) = Matrix.trace ((A*R x*A)*Z) := by
    rw [coef,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [he,← smul_eq_mul,← Matrix.trace_smul,← Matrix.smul_mul,← recon hp]
  simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,coef]

lemma energy_nonneg (A : M p n) : 0 ≤ energy A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma cutoff (hp : 5 ≤ p) (S : Finset (P p n)) (K : ℝ)
    (hs : (((S ×ˢ S).image (fun z => z.1 + z.2)).card : ℝ) ≤ K * (p:ℝ)^n)
    (a : P p n → ℝ) (Z : M p n) (ε : ℝ) (hz : ∀ y, ‖coef y Z‖ ≤ ε)
    (x : P p n) :
    ‖coef x (blend S a * Z * blend S a)‖^2 ≤
      K * ε^2 * energy (blend S a * R x * blend S a) := by
  have hp0 : 0 < p := by omega
  let T := support S x
  let A := blend S a
  let B := A * R x * A
  have he : (p:ℂ)^n * coef x (A*Z*A) = ∑ y ∈ T, coef y B * coef y Z := by
    rw [pairing hp]
    exact (sum_subset (subset_univ T) fun y _ hy => by
      change coef y (blend S a * R x * blend S a) * _ = _
      rw [supported hp S a x y hy,zero_mul]).symm
  have ht : (T.card:ℝ) ≤ K * (p:ℝ)^n :=
    le_trans (Nat.cast_le.mpr card_image_le) hs
  have hb : (∑ y ∈ T, ‖coef y B‖^2) ≤ (p:ℝ)^n * energy B := by
    rw [← coef_energy hp]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _)
  have hd : (∑ y ∈ T, ‖coef y Z‖^2) ≤ K * (p:ℝ)^n * ε^2 := by
    refine le_trans (sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hz y) 2) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((p:ℝ)^n)^2)
  change ((p:ℝ)^n)^2 * ‖coef x (A*Z*A)‖^2 ≤ _ * (K * ε^2 * energy B)
  calc
    _ = ‖∑ y ∈ T, coef y B * coef y Z‖^2 := by
      rw [← he,norm_mul,norm_pow,Complex.norm_natCast,mul_pow]
    _ ≤ (∑ y ∈ T, ‖coef y B‖ * ‖coef y Z‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le T (fun y => coef y B * coef y Z)
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq T (fun y => ‖coef y B‖) (fun y => ‖coef y Z‖)
    _ ≤ ((p:ℝ)^n * energy B) * (K * (p:ℝ)^n * ε^2) :=
      mul_le_mul hb hd (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by positivity) (energy_nonneg _))
    _ = _ := by ring

end
end Reflection
open Reflection

theorem Conjectures.BenGreen.U4Reflection : (
by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    let dot := fun (a x : V) => ∑ i, a i * x i
    let e := fun z : ZMod p => (ZMod.stdAddChar z : ℂ)
    ∀ (S : Finset (V × V)) (K : ℝ), S.Nonempty → (S.card : ℝ) ≤ N → 1 ≤ K →
    ((((S ×ˢ S).image (fun z => z.1 + z.2)).card : ℕ) : ℝ) ≤ K * N →
    let R := fun z : V × V => Matrix.of (fun x y : V => if y = 2 • z.1 - x then e (2 * dot z.2 (x - z.1)) else 0)
    ∀ a : V × V → ℝ, (∀ z ∈ S, |a z| ≤ 1) →
    let A := ((p : ℂ)^n)⁻¹ • (∑ z ∈ S, (a z : ℂ) • R z)
    ∀ (Z : Matrix V V ℂ) (ε : ℝ), 0 ≤ ε → (∀ z, ‖Matrix.trace (R z * Z)‖ ≤ ε) →
    (∑ x : V, ∑ y : V, ‖(A * Z * A) x y‖^2) ≤ K * ε^2) := by
  intro p _ hp n V N dot e S K _ hs hk hsum R a ha A Z ε _ hz
  have hp0 : 0 < p := by omega
  have hpos : 0 ≤ K := by linarith
  have he : energy A ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (energy_nonneg A) (blend_energy hp S hs a ha) 2
  change energy (A * Z * A) ≤ K * ε^2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)^n)
  rw [← coef_energy hp]
  calc
    _ ≤ ∑ x, K * ε^2 * energy (A * Reflection.R x * A) :=
      Finset.sum_le_sum fun x _ => cutoff hp S K hsum a Z ε hz x
    _ = K * ε^2 * ((p:ℝ)^n * energy A ^ 2) := by
      rw [← Finset.mul_sum,total hp]
    _ ≤ K * ε^2 * ((p:ℝ)^n * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = _ := by ring
