import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Separable

/-
A217785, local argument. We compute the clipped valuation profile by
Gauss norms and recover exact inter-root shells by second differences.
An integrality obstruction for the two colors, supplemented by a derivative
bound in the binary exceptional case, controls the inter-color energy.
-/

noncomputable section
namespace ShortSeries
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def vp (x : PadicAlgCl p) : ℝ := -Real.log ‖x‖ / Real.log p

lemma logP (p : ℕ) [h : Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast h.out.one_lt)

lemma vp_mul {x y : PadicAlgCl p} (hx : x ≠ 0) (hy : y ≠ 0) :
    vp (x*y) = vp x + vp y := by
  rw [vp, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy), vp, vp]
  ring

lemma vp_pow (x : PadicAlgCl p) (n : ℕ) :
    vp (x^n) = n * vp x := by
  rw [vp, norm_pow, Real.log_pow, vp]
  ring

lemma vp_nonneg {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) : 0 ≤ vp x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hx)) (logP p).le

lemma vp_eq_zero {x : PadicAlgCl p} (hx : ‖x‖ = 1) : vp x = 0 := by
  simp [vp, hx]

lemma vp_lt {x y : PadicAlgCl p} (hy : y ≠ 0) (h : ‖y‖ < ‖x‖) : vp x < vp y :=
  (div_lt_div_iff_of_pos_right (logP p)).mpr
    (neg_lt_neg (Real.log_lt_log (norm_pos_iff.mpr hy) h))

lemma nat_norm_lt_one (n : ℕ) :
    ‖(n : PadicAlgCl p)‖ < 1 ↔ p ∣ n := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_natCast_lt_one_iff]

lemma vp_p (p : ℕ) [h : Fact p.Prime] : vp (p : PadicAlgCl p) = 1 := by
  rw [vp, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_p, Real.log_inv, neg_neg, div_self (logP p).ne']

lemma norm_sub (x y : PadicAlgCl p) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using PadicAlgCl.isNonarchimedean p x (-y)

lemma norm_sub_eq {x y : PadicAlgCl p} (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  refine le_antisymm ((norm_sub _ _).trans (max_le le_rfl h.le)) ?_
  have t := PadicAlgCl.isNonarchimedean p (x-y) y
  rw [sub_add_cancel] at t
  exact (le_max_iff.mp t).resolve_right h.not_ge

lemma norm_unity {ζ : PadicAlgCl p} {m : ℕ} (hm : m ≠ 0) (h : ζ ^ m = 1) : ‖ζ‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg ζ) zero_le_one hm).mp (by rw [← norm_pow, h, norm_one, one_pow])

lemma norm_adjoin {ζ x : PadicAlgCl p} (hz : ‖ζ‖ = 1)
    (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))) : ‖x‖ ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx, hz]
  | algebraMap r =>
    change ‖(r : PadicAlgCl p)‖ ≤ 1
    exact IsUltrametricDist.norm_intCast_le_one _ _
  | add x y hx hy ix iy =>
    exact (PadicAlgCl.isNonarchimedean p x y).trans (max_le ix iy)
  | mul x y hx hy ix iy =>
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ix (norm_nonneg y)).trans (by simpa using iy)

lemma frob_adjoin {ζ x : PadicAlgCl p} {k : ℕ} (hz : ζ ^ p ^ k = ζ)
    (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))) :
    ∃ y ∈ Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p)), x ^ p ^ k - x = p*y := by
  let S := Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨0, S.zero_mem, ?_⟩
    rw [Set.mem_singleton_iff.mp hx, hz, sub_self, mul_zero]
  | algebraMap r =>
    have h : (p : ℤ) ∣ r ^ p ^ k - r := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_pow, ZMod.pow_card_pow, sub_self]
    obtain ⟨s,hs⟩ := h
    refine ⟨s, S.intCast_mem _, ?_⟩
    change _ = (p : PadicAlgCl p) * (algebraMap ℤ (PadicAlgCl p)) s
    simpa only [map_sub, map_pow, map_mul, map_natCast] using
      congrArg (algebraMap ℤ (PadicAlgCl p)) hs
  | add x y hx hy ix iy =>
    obtain ⟨a,ha,hax⟩ := ix
    obtain ⟨b,hb,hby⟩ := iy
    obtain ⟨r,hr⟩ := exists_add_pow_prime_pow_eq hp.out (⟨x,hx⟩ : S) (⟨y,hy⟩ : S) k
    have eq : (x+y)^p^k = x^p^k + y^p^k + p * x * y * (r : PadicAlgCl p) := by
      simpa using congrArg (fun z : S => (z : PadicAlgCl p)) hr
    refine ⟨a+b+x*y*(r : PadicAlgCl p),
      S.add_mem (S.add_mem ha hb) (S.mul_mem (S.mul_mem hx hy) r.property), ?_⟩
    rw [eq]
    linear_combination hax + hby
  | mul x y hx hy ix iy =>
    obtain ⟨a,ha,hax⟩ := ix
    obtain ⟨b,hb,hby⟩ := iy
    refine ⟨a*y^p^k + x*b, S.add_mem (S.mul_mem ha (S.pow_mem hy _)) (S.mul_mem hx hb), ?_⟩
    rw [mul_pow]
    linear_combination y^p^k*hax + x*hby

lemma vp_adjoin {ζ x : PadicAlgCl p} {m : ℕ}
    (hm : 0 < m) (hcp : p.Coprime m) (hz : ζ ^ m = 1)
    (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))) (hn : x ≠ 0) :
    ∃ k : ℕ, vp x = k := by
  have hζ := norm_unity hm.ne' hz
  have hexp : 1 < p ^ m.totient :=
    one_lt_pow₀ hp.out.one_lt (Nat.totient_pos.mpr hm).ne'
  have hzm : ζ ^ p ^ m.totient = ζ := by
    obtain ⟨s,hs⟩ := (Nat.modEq_iff_dvd' hexp.le).mp (Nat.ModEq.pow_totient hcp).symm
    have : p ^ m.totient = m*s+1 := by omega
    rw [this, pow_succ, pow_mul, hz, one_pow, one_mul]
  obtain ⟨N,hN⟩ := exists_nat_gt (vp x)
  induction N generalizing x with
  | zero =>
    exact False.elim ((vp_nonneg (norm_adjoin hζ hx)).not_gt (by simpa using hN))
  | succ N ih =>
    rcases (norm_adjoin hζ hx).eq_or_lt with e|hlt
    · exact ⟨0, by simp [vp_eq_zero e]⟩
    obtain ⟨y,hy,he⟩ := frob_adjoin hzm hx
    have hq : ‖x^p^m.totient‖ < ‖x‖ := by
      rw [norm_pow]
      simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hn) hlt hexp
    have hxy : ‖(p : PadicAlgCl p)*y‖ = ‖x‖ := by
      rw [← he, norm_sub_rev, norm_sub_eq hq]
    have hn' : (p : PadicAlgCl p)*y ≠ 0 := norm_ne_zero_iff.mp (by
      rw [hxy]; exact norm_ne_zero_iff.mpr hn)
    have hy' := right_ne_zero_of_mul hn'
    have hxy' : vp x = 1 + vp y := by
      rw [← vp_p p, ← vp_mul (left_ne_zero_of_mul hn') hy']
      simp [vp, hxy]
    obtain ⟨i,hi⟩ := ih hy hy' (by push_cast at hN; linarith)
    exact ⟨i+1, by rw [hxy', hi]; push_cast; ring⟩

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

abbrev av (p : ℕ) [Fact p.Prime] := NormedField.toAbsoluteValue (PadicAlgCl p)

def scale (p : ℕ) (D : ℝ) := Real.exp (-Real.log p / D)

lemma scale_pos (p : ℕ) (D : ℝ) : 0 < scale p D := Real.exp_pos _

def lg (p : ℕ) (D x : ℝ) := -D * Real.log x / Real.log p

lemma lg_mul (p : ℕ) (D : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    lg p D (x*y) = lg p D x + lg p D y := by
  rw [lg, Real.log_mul hx hy, lg, lg]
  ring

lemma lg_norm (D : ℝ) (x : PadicAlgCl p) : lg p D ‖x‖ = D * vp x := by
  rw [lg, vp]
  ring

lemma lg_scale {D : ℝ} (hD : 0 < D) : lg p D (scale p D) = 1 := by
  rw [lg, scale, Real.log_exp]
  have hl := (logP p).ne'
  field_simp

lemma lg_anti {x y D : ℝ} (hD : 0 < D) (hx : 0 < x) (h : x ≤ y) :
    lg p D y ≤ lg p D x := by
  apply div_le_div_of_nonneg_right _ (logP p).le
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hx h) (neg_nonpos.mpr hD.le)

lemma lg_max {x y D : ℝ} (hD : 0 < D) (hx : 0 < x) (hy : 0 < y) :
    lg p D (max x y) = min (lg p D x) (lg p D y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (lg_anti hD hx h)]
  · rw [max_eq_left h, min_eq_left (lg_anti hD hy h)]

def gv (D : ℝ) (P : (PadicAlgCl p)[X]) :=
  lg p D (gaussNorm (av p) (scale p D) P)

lemma gn_pos (D : ℝ) {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    0 < gaussNorm (av p) (scale p D) P :=
  lt_of_le_of_ne (gaussNorm_nonneg _ _ (scale_pos p D).le)
    (Ne.symm (mt (gaussNorm_eq_zero_iff (av p) P (fun x => (show ‖x‖ = 0 → x = 0 from norm_eq_zero.mp)) (scale_pos p D)).mp hP))

lemma gv_mul (D : ℝ) {P Q : (PadicAlgCl p)[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    gv D (P * Q) = gv D P + gv D Q := by
  unfold gv
  rw [gaussNorm_mul (v := av p) (PadicAlgCl.isNonarchimedean p) (scale_pos p D)]
  exact lg_mul _ _ (gn_pos D hP).ne' (gn_pos D hQ).ne'

lemma gv_one (p : ℕ) [Fact p.Prime] (D : ℝ) :
    gv D (1 : (PadicAlgCl p)[X]) = 0 := by
  unfold gv
  rw [← C_1 (R := PadicAlgCl p), gaussNorm_C, map_one]
  simp [lg]

lemma gn_linear (D : ℝ) (x : PadicAlgCl p) :
    gaussNorm (av p) (scale p D) (X + C x) = max (scale p D) ‖x‖ := by
  have h0 := le_gaussNorm (av p) (X + C x) (scale_pos p D).le 0
  have h1 := le_gaussNorm (av p) (X + C x) (scale_pos p D).le 1
  simp only [coeff_add, coeff_X, coeff_C, one_ne_zero, ↓reduceIte, add_zero,
    zero_add, map_one, pow_one, pow_zero, mul_one, one_mul] at h0 h1
  apply le_antisymm _ (max_le h1 h0)
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm (av p) (scale p D) (X + C x)
  rw [hi, coeff_add, coeff_X, coeff_C]
  by_cases h : 1 = i
  · subst i; simp
  by_cases h' : i = 0
  · subst i; simp
  simp only [h, h', ↓reduceIte, add_zero, map_zero, zero_mul]
  exact (scale_pos p D).le.trans (le_max_left _ _)

lemma gv_linear {D : ℝ} (hD : 0 < D) {x : PadicAlgCl p} (hx : x ≠ 0) :
    gv D (X + C x) = min 1 (D * vp x) := by
  rw [gv, gn_linear, lg_max hD (scale_pos p D) (norm_pos_iff.mpr hx), lg_scale hD, lg_norm]

lemma gv_term {D : ℝ} (hD : 0 < D) {x : PadicAlgCl p} (hx : x ≠ 0) (i : ℕ) :
    lg p D ((av p) x * (scale p D)^i) = D * vp x + i := by
  change lg p D (‖x‖ * (scale p D)^i) = _
  rw [lg_mul p D (norm_ne_zero_iff.mpr hx) (pow_ne_zero _ (scale_pos p D).ne')]
  change lg p D ‖x‖ + _ = _
  rw [lg_norm, show lg p D (scale p D ^ i) = (i : ℝ) from ?_]
  calc
    _ = (i : ℝ) * lg p D (scale p D) := by rw [lg, Real.log_pow, lg]; ring
    _ = _ := by rw [lg_scale hD, mul_one]

lemma gv_le {D : ℝ} (hD : 0 < D) {P : (PadicAlgCl p)[X]} {i : ℕ} (hi : P.coeff i ≠ 0) :
    gv D P ≤ D * vp (P.coeff i) + i := by
  rw [gv, ← gv_term hD hi]
  exact lg_anti hD (mul_pos (norm_pos_iff.mpr hi) (pow_pos (scale_pos p D) _))
    (le_gaussNorm _ _ (scale_pos p D).le _)

lemma gv_eq {D : ℝ} (hD : 0 < D) {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    ∃ i : ℕ, P.coeff i ≠ 0 ∧ gv D P = D * vp (P.coeff i) + i := by
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm (av p) (scale p D) P
  have hn : P.coeff i ≠ 0 := by
    intro he
    have := gn_pos D hP
    rw [hi, he, map_zero, zero_mul] at this
    exact lt_irrefl _ this
  exact ⟨i, hn, by rw [gv, hi, gv_term hD hn]⟩

def linProd {K : Type*} [CommRing K] (A : Finset K) : K[X] :=
  ∏ x ∈ A, (X - C x)

lemma linProd_monic {K : Type*} [CommRing K] (A : Finset K) : (linProd A).Monic :=
  monic_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)

def clipped (A : Finset (PadicAlgCl p)) (ζ : PadicAlgCl p) (D : ℝ) :=
  ∑ x ∈ A, min 1 (D * vp (x - ζ))

lemma tay_ne {K : Type*} [Field K] {P : K[X]} (z : K) (hP : P ≠ 0) :
    taylor z P ≠ 0 := by
  intro he
  exact hP ((taylor_injective z) (he.trans (map_zero _).symm))

lemma gv_prod {D : ℝ} (hD : 0 < D) (A : Finset (PadicAlgCl p)) {ζ : PadicAlgCl p}
    (hζ : ζ ∉ A) : gv D (taylor ζ (linProd A)) = clipped A ζ D := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [linProd, clipped, gv_one]
  | @insert a s ha ih =>
    have hs := fun h : ζ ∈ s => hζ (Finset.mem_insert_of_mem h)
    have hz : ζ - a ≠ 0 := sub_ne_zero.mpr (fun h => hζ (by rw [h]; simp))
    rw [show linProd (insert a s) = (X - C a) * linProd s from Finset.prod_insert ha,
      taylor_mul, gv_mul _ (tay_ne _ (monic_X_sub_C a).ne_zero)
        (tay_ne _ (linProd_monic s).ne_zero), ih hs, map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub, gv_linear hD hz]
    have hsame : vp (ζ - a) = vp (a - ζ) := by simp only [vp, norm_sub_rev ζ a]
    rw [hsame, clipped, clipped, Finset.sum_insert ha]

lemma translated_coeff (P : ℤ[X]) (ζ : PadicAlgCl p) (i : ℕ) :
    (taylor ζ (P.map (algebraMap ℤ (PadicAlgCl p)))).coeff i ∈
      Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p)) := by
  let S := Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))
  rw [taylor_coeff, hasseDeriv_map, eval_map_algebraMap]
  generalize hasseDeriv i P = Q
  induction Q using Polynomial.induction_on' with
  | add a b ia ib => rw [map_add]; exact S.add_mem ia ib
  | monomial j b =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
    exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem (Algebra.subset_adjoin (by simp)) _)

lemma clipped_integer {m : ℕ} (hm : 0 < m) (hcp : p.Coprime m) {ζ : PadicAlgCl p}
    (hz : ζ ^ m = 1) {A : Finset (PadicAlgCl p)} (hζ : ζ ∉ A)
    {P : ℤ[X]} (hP : P.map (algebraMap ℤ (PadicAlgCl p)) = linProd A) (D : ℕ) :
    ∃ n : ℕ, clipped A ζ D = n := by
  by_cases h0 : D = 0
  · exact ⟨0, by simp [clipped, h0]⟩
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  obtain ⟨i,hi,he⟩ := gv_eq hD (tay_ne ζ (linProd_monic A).ne_zero)
  have ht := translated_coeff P ζ i
  rw [hP] at ht
  obtain ⟨k,hk⟩ := vp_adjoin hm hcp hz ht hi
  exact ⟨D*k+i, by rw [← gv_prod hD A hζ, he, hk]; push_cast; rfl⟩
end ShortSeries
end

noncomputable section
namespace ShortSeries

variable {p n r m : ℕ}

structure Shape (p n r m : ℕ) : Prop where
  prime : p.Prime
  hr : 0 < r
  hm : 0 < m
  cop : p.Coprime m
  eq : n + 1 = p ^ r * m ∨ n = p ^ r * m

lemma Shape.bound (s : Shape p n r m) : p ^ r ≤ n + 1 := by
  have : p ^ r ≤ p ^ r * m := Nat.le_mul_of_pos_right _ s.hm
  rcases s.eq with he | he <;> omega

lemma Shape.pr (s : Shape p n r m) : 1 < p ^ r :=
  one_lt_pow₀ s.prime.one_lt s.hr.ne'

lemma Shape.low (s : Shape p n r m) {u : ℕ} (hu : u ≤ r) :
    (n + 1) % p ^ u ≤ 1 := by
  have hd : p ^ u ∣ p ^ r * m := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hu) _
  rcases s.eq with he | he
  · simp [he, Nat.mod_eq_zero_of_dvd hd]
  · rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
    exact Nat.mod_le _ _

lemma Shape.high (s : Shape p n r m) {u : ℕ} (hu : r < u) :
    p ^ r ≤ (n + 1) % p ^ u := by
  by_contra! h
  have he : (n+1) % p ^ u = (n+1) % p ^ r :=
    (Nat.mod_eq_of_lt h).symm.trans (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hu.le))
  have hz : ¬p ^ u ∣ p ^ r * m := by
    intro hd
    have hf := dvd_trans (Nat.pow_dvd_pow p hu) hd
    rw [pow_succ] at hf
    exact s.prime.coprime_iff_not_dvd.mp s.cop
      (Nat.dvd_of_mul_dvd_mul_left (pow_pos s.prime.pos _) hf)
  have hd := dvd_mul_right (p ^ r) m
  rcases s.eq with heq | heq
  · rw [heq, Nat.mod_eq_zero_of_dvd hd] at he
    exact hz (Nat.dvd_of_mod_eq_zero he)
  · rw [heq, Nat.add_mod _ 1 (p ^ r), Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt s.pr] at he
    have h1 := Nat.mod_add_div (p^r*m+1) (p^u)
    rw [he] at h1
    apply hz
    exact ⟨(p^r*m+1)/(p^u), by omega⟩

lemma carry_iff {N j q : ℕ} (hj : j ≤ N) (hq : 0 < q) :
    q ≤ j % q + (N-j) % q ↔ N % q < j % q := by
  have h1 := Nat.mod_lt j hq
  have h2 := Nat.mod_lt (N-j) hq
  have he : N % q = (j % q + (N-j) % q) % q := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hj]
  rw [he]
  by_cases hc : q ≤ j % q + (N-j) % q
  · rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (show j % q + (N-j) % q - q < q by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge hc)]
    omega

lemma Shape.choose_lower (s : Shape p n r m) {k j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n+1)
    (hu : j < p ^ (k+1)) : r - k ≤ ((n+1).choose j).factorization p := by
  let b := Nat.log p (n+1) + r + 1
  rw [Nat.factorization_choose (b := b) s.prime hjn (by unfold b; omega)]
  have he : r-k = (Finset.Ico (k+1) (r+1)).card := by rw [Nat.card_Ico]; omega
  rw [he]
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_filter, Finset.mem_Ico, carry_iff hjn (pow_pos s.prime.pos _),
    Nat.mod_eq_of_lt (hu.trans_le (Nat.pow_le_pow_right s.prime.pos hi.1))]
  exact ⟨by unfold b; omega, (s.low (by omega : i ≤ r)).trans_lt hj⟩

lemma Shape.choose_upper (s : Shape p n r m) {k j : ℕ} (_hkr : k ≤ r)
    (hlo : p^k ∣ j) (hhi : j ≤ p^r) :
    ((n+1).choose j).factorization p ≤ r - k := by
  let b := Nat.log p (n+1) + 1
  have hjn := hhi.trans s.bound
  rw [Nat.factorization_choose (b := b) s.prime hjn (by unfold b; omega)]
  have he : r-k = (Finset.Ico (k+1) (r+1)).card := by rw [Nat.card_Ico]; omega
  rw [he]
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter, carry_iff hjn (pow_pos s.prime.pos _)] at hi
  rw [Finset.mem_Ico]
  have hki : k < i := by
    by_contra! h
    have e := Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow p h) hlo)
    exact Nat.not_lt_zero _ (hi.2.trans_eq e)
  have hir : i ≤ r := by
    by_contra! h
    exact (s.high h).not_gt (hi.2.trans_le ((Nat.mod_le j _).trans hhi))
  omega

lemma Shape.choose_eq (s : Shape p n r m) {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    ((n+1).choose (p^k)).factorization p = r - k := by
  have hhi := Nat.pow_le_pow_right s.prime.pos hkr
  apply le_antisymm (s.choose_upper hkr dvd_rfl hhi)
  exact s.choose_lower (one_lt_pow₀ s.prime.one_lt (by omega)) (hhi.trans s.bound)
    (Nat.pow_lt_pow_right s.prime.one_lt (by omega))

variable [hp : Fact p.Prime]

lemma vp_nat_cop {m : ℕ} (h : p.Coprime m) : vp (m : PadicAlgCl p) = 0 := by
  apply vp_eq_zero
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact h

lemma vp_nat_product (r : ℕ) {m : ℕ} (hm : 0 < m) (hc : p.Coprime m) :
    vp ((p : PadicAlgCl p) ^ r * (m : PadicAlgCl p)) = r := by
  have h0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h1 : (m : PadicAlgCl p) ≠ 0 := by exact_mod_cast hm.ne'
  rw [vp_mul (pow_ne_zero _ h0) h1, vp_pow, vp_p, vp_nat_cop hc, mul_one, add_zero]

lemma vp_nat (n : ℕ) : vp (n : PadicAlgCl p) = n.factorization p := by
  by_cases hn : n = 0
  · simp [hn, vp]
  have h := vp_nat_product (n.factorization p) (Nat.ordCompl_pos p hn)
    (Nat.coprime_ordCompl hp.out hn)
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at h
  exact h

lemma vp_int (n : ℤ) : vp (n : PadicAlgCl p) = n.natAbs.factorization p := by
  rw [← vp_nat (p := p)]
  cases n with
  | ofNat k => simp
  | negSucc k =>
    simp [vp]
    rw [← neg_add, norm_neg, add_comm (1 : PadicAlgCl p)]

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Finset
def base (p δ : ℕ) (k : ℕ) := if k = 0 then δ else p ^ k

def width (p δ : ℕ) (k : ℕ) :=
  if k = 0 then p - δ else p ^ k * (p - 1)

lemma width_zero (p δ : ℕ) : width p δ 0 = p - δ := by simp [width]
lemma width_succ (p δ k : ℕ) : width p δ (k+1) = p ^ (k+1) * (p-1) := by simp [width]

variable {p δ r k : ℕ}

lemma base_next (hp : 2 ≤ p) (hδ : δ ≤ 2) (k : ℕ) :
    base p δ k + width p δ k = base p δ (k+1) := by
  cases k with
  | zero => simp [base, width]; omega
  | succ k =>
    rw [width_succ, show base p δ (k+1) = p^(k+1) by simp [base],
      show base p δ (k+1+1) = p^(k+1+1) by simp [base], pow_succ _ (k+1)]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have : p^(k+1) ≤ p^(k+1)*p := Nat.le_mul_of_pos_right _ (by omega)
    omega

lemma width_mono (hp : 2 ≤ p) (δ : ℕ) : Monotone (width p δ) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero =>
    rw [width_zero, width_succ, pow_one]
    exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  | succ i =>
    rw [width_succ, width_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

def budget (p δ r : ℕ) (D : ℝ) :=
  (δ : ℝ) + ∑ i ∈ range r, min D (width p δ i : ℝ)

lemma budget_succ (p δ r : ℕ) (D : ℝ) :
    budget p δ (r+1) D = budget p δ r D + min D (width p δ r : ℝ) := by
  rw [budget, budget, sum_range_succ, add_assoc]

lemma sum_width (hp : 2 ≤ p) (hδ : δ ≤ 2) (r : ℕ) :
    δ + ∑ i ∈ range r, width p δ i = base p δ r := by
  induction r with
  | zero => simp [base]
  | succ r ih => rw [sum_range_succ, ← add_assoc, ih, base_next hp hδ]

lemma budget_le (hp : 2 ≤ p) (hδ : δ ≤ 2) (D : ℝ) (hk : k ≤ r) :
    budget p δ r D ≤ (↑(r-k) : ℝ)*D + base p δ k := by
  induction r, hk using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, ← sum_width hp hδ, budget]
    push_cast
    gcongr
    exact min_le_right _ _
  | succ r h ih =>
    rw [budget_succ, Nat.succ_sub h, Nat.cast_succ]
    linarith [min_le_left D (width p δ r : ℝ)]

lemma budget_attain (hp : 2 ≤ p) (hδ : δ ≤ 2) (r : ℕ) (D : ℝ) :
    ∃ k ≤ r, budget p δ r D = (↑(r-k) : ℝ)*D + base p δ k := by
  induction r with
  | zero => exact ⟨0,le_rfl,by simp [base,budget]⟩
  | succ r ih =>
    rcases le_total D (width p δ r : ℝ) with h | h
    · obtain ⟨k,hk,he⟩ := ih
      refine ⟨k, by omega, ?_⟩
      rw [budget_succ, min_eq_left h, he, Nat.succ_sub hk, Nat.cast_succ]
      ring
    · refine ⟨r+1,le_rfl,?_⟩
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, ← sum_width hp hδ, budget]
      push_cast
      congr 1
      apply sum_congr rfl
      intro i hi
      exact min_eq_right ((Nat.cast_le.mpr (width_mono hp δ
        (Nat.le_of_lt_succ (mem_range.mp hi)))).trans h)

lemma budget_le_linear (hp : 2 ≤ p) (hδ : δ ≤ 2) (D : ℝ) (_hr : 0 < r) :
    budget p δ r D ≤ (r : ℝ) * D + δ := by
  simpa [base] using budget_le hp hδ D (Nat.zero_le r)

variable {n m : ℕ}

lemma Shape.budget_choose (s : Shape p n r m) (hδ : δ ≤ 2) {D : ℝ} (hD : 0 < D)
    {j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n+1) :
    budget p δ r D ≤ D * ((n+1).choose j).factorization p + j := by
  let k := min r (Nat.log p j)
  have hkr : k ≤ r := min_le_left _ _
  have hk1 : base p δ k ≤ j := by
    unfold base
    split
    · omega
    · exact Nat.pow_le_of_le_log (by omega) (min_le_right r (Nat.log p j))
  have hk2 : r-k ≤ ((n+1).choose j).factorization p := by
    rcases le_total r (Nat.log p j) with h | h
    · simp [k, min_eq_left h]
    · unfold k
      rw [min_eq_right h]
      exact s.choose_lower hj hjn (Nat.lt_pow_succ_log_self s.prime.one_lt j)
  apply (budget_le s.prime.two_le hδ D hkr).trans
  rw [mul_comm D]
  gcongr

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial

def tri (K : Type*) [CommRing K] (n : ℕ) : K[X] :=
  X^(n+1) - C ((n:K)+1)*X + C (n : K)

lemma tri_eval {K : Type*} [CommRing K] (n : ℕ) (x : K) :
    eval x (tri K n) = x^(n+1) - ((n:K)+1)*x + n := by simp [tri]

lemma tri_deriv {K : Type*} [CommRing K] (n : ℕ) (x : K) :
    eval x (derivative (tri K n)) = ((n:K)+1)*(x^n - 1) := by
  simp [tri]
  ring

lemma tri_coeff {K : Type*} [CommRing K] (n : ℕ) (ζ : K) {j : ℕ} (hj : 2 ≤ j) :
    (taylor ζ (tri K n)).coeff j = ζ^(n+1-j) * ((n+1).choose j : K) := by
  have hj0 : j ≠ 0 := by omega
  have hj1 : 1 ≠ j := by omega
  rw [tri, map_add, map_sub, taylor_X_pow, taylor_mul, taylor_X, taylor_C, taylor_C,
    coeff_add, coeff_sub, coeff_X_add_C_pow, coeff_C_mul]
  simp [coeff_X, coeff_C, hj0, hj1]

lemma tri_const {K : Type*} [CommRing K] (n : ℕ) (ζ : K) :
    (taylor ζ (tri K n)).coeff 0 = ζ^(n+1) - ((n:K)+1)*ζ + n := by
  rw [taylor_coeff, hasseDeriv_zero]
  exact tri_eval n ζ

lemma tri_linear {K : Type*} [CommRing K] (n : ℕ) (ζ : K) :
    (taylor ζ (tri K n)).coeff 1 = ((n:K)+1)*(ζ^n - 1) := by
  rw [taylor_coeff, hasseDeriv_one, tri_deriv]

variable {p n m r : ℕ} [hp : Fact p.Prime] {ζ : PadicAlgCl p}

lemma unity_expand (hζ : ‖ζ‖ = 1) (m : ℕ) :
    ∃ x : PadicAlgCl p, ‖x‖ ≤ 1 ∧
      ζ^m = 1 + (m:PadicAlgCl p)*(ζ-1) + (ζ-1)^2*x := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨x,hx,he⟩ := ih
    refine ⟨(m:PadicAlgCl p)+ζ*x, ?_, ?_⟩
    · apply (PadicAlgCl.isNonarchimedean p _ _).trans
      exact max_le (IsUltrametricDist.norm_natCast_le_one _ _) (by rw [norm_mul, hζ, one_mul]; exact hx)
    · rw [pow_succ, he, Nat.cast_succ]
      ring

lemma unity_separation (hm : 0 < m) (hc : p.Coprime m) (hz : ζ^m = 1) (hn : ζ ≠ 1) :
    ‖1-ζ‖ = 1 := by
  have hζ := norm_unity hm.ne' hz
  obtain ⟨x,hx,he⟩ := unity_expand hζ m
  have hh : (m:PadicAlgCl p) = (1-ζ)*x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [hz] at he
    linear_combination -he
  have h1 : ‖(m:PadicAlgCl p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
      Padic.norm_natCast_eq_one_iff]
    exact hc
  rw [hh, norm_mul] at h1
  apply le_antisymm ((norm_sub _ _).trans (max_le (norm_one.le) hζ.le))
  exact h1.ge.trans (mul_le_of_le_one_right (norm_nonneg _) hx)

lemma Shape.zpow (_s : Shape p n r m) (hz : ζ^m = 1) : ζ ^ (p ^ r * m) = 1 := by
  rw [mul_comm, pow_mul, hz, one_pow]

lemma Shape.tri_c (s : Shape p n r m) (hz : ζ^m = 1) :
    (taylor ζ (tri (PadicAlgCl p) n)).coeff 0 =
      (p:PadicAlgCl p)^r * (m:PadicAlgCl p) * (1-ζ) := by
  rw [tri_const]
  have e := s.zpow hz
  rcases s.eq with he|he
  · have h : (n:PadicAlgCl p) + 1 = (p:PadicAlgCl p)^r * m := by exact_mod_cast he
    rw [he, e, ← h]
    ring
  · rw [pow_succ, he, e]
    push_cast
    ring

lemma Shape.tri_c_vp (s : Shape p n r m) (hz : ζ^m = 1) (hn : ζ ≠ 1) :
    (taylor ζ (tri (PadicAlgCl p) n)).coeff 0 ≠ 0 ∧
      vp ((taylor ζ (tri (PadicAlgCl p) n)).coeff 0) = r := by
  have hp0 : (p:PadicAlgCl p) ≠ 0 := by exact_mod_cast s.prime.ne_zero
  have hm0 : (m:PadicAlgCl p) ≠ 0 := by exact_mod_cast s.hm.ne'
  have h := mul_ne_zero (pow_ne_zero r hp0) hm0
  have h' := sub_ne_zero.mpr hn.symm
  rw [s.tri_c hz, vp_mul h h', vp_nat_product r s.hm s.cop,
    vp_eq_zero (unity_separation s.hm s.cop hz hn), add_zero]
  exact ⟨mul_ne_zero h h',rfl⟩

lemma Shape.tri_l_vp (s : Shape p n r m) (hz : ζ^m = 1)
    (hne : (taylor ζ (tri (PadicAlgCl p) n)).coeff 1 ≠ 0) :
    ζ ≠ 1 ∧ (r:ℝ) ≤ vp ((taylor ζ (tri (PadicAlgCl p) n)).coeff 1) := by
  rw [tri_linear] at hne ⊢
  have h1 := right_ne_zero_of_mul hne
  refine ⟨fun h => h1 (by rw [h, one_pow, sub_self]), ?_⟩
  rcases s.eq with he|he
  · rw [vp_mul (left_ne_zero_of_mul hne) h1,
      show (n:PadicAlgCl p) + 1 = (p:PadicAlgCl p)^r * (m:PadicAlgCl p) by exact_mod_cast he,
      vp_nat_product r s.hm s.cop]
    exact le_add_of_nonneg_right (vp_nonneg ((norm_sub _ _).trans
      (max_le (by rw [norm_pow, norm_unity s.hm.ne' hz, one_pow]) norm_one.le)))
  · exact False.elim (h1 (by rw [he,s.zpow hz,sub_self]))

lemma tri_h_vp (hz : ‖ζ‖ = 1) {j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n+1) :
    (taylor ζ (tri (PadicAlgCl p) n)).coeff j ≠ 0 ∧
    vp ((taylor ζ (tri (PadicAlgCl p) n)).coeff j) = ((n+1).choose j).factorization p := by
  have hz0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hj0 : (((n+1).choose j):PadicAlgCl p) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hjn
  have h := pow_ne_zero (n+1-j) hz0
  rw [tri_coeff n _ hj, vp_mul h hj0, vp_nat, vp_pow, vp_eq_zero hz, mul_zero, zero_add]
  exact ⟨mul_ne_zero h hj0,rfl⟩

def loss (ζ : PadicAlgCl p) : ℕ := by
  classical
  exact if ζ = 1 then 2 else 0

lemma loss_eq (hz : ζ = 1) : loss ζ = 2 := by
  classical
  simp [loss,hz]
lemma loss_ne (hz : ζ ≠ 1) : loss ζ = 0 := by
  classical
  simp [loss,hz]
lemma loss_le (ζ : PadicAlgCl p) : loss ζ ≤ 2 := by
  classical
  unfold loss; split <;> omega

lemma Shape.gv_tri (s : Shape p n r m) (hz : ζ ^ m = 1) {D : ℝ} (hD : 0 < D) :
    gv D (taylor ζ (tri (PadicAlgCl p) n)) = budget p (loss ζ) r D := by
  have hζ := norm_unity s.hm.ne' hz
  have hn2 : 2 ≤ n+1 := s.pr.trans_le s.bound
  obtain ⟨hn2',he2⟩ := tri_h_vp hζ (le_refl 2) hn2
  apply le_antisymm
  · obtain ⟨k,hk,he⟩ := budget_attain s.prime.two_le (loss_le ζ) r D
    rw [he]
    by_cases h0 : k = 0
    · rw [h0, Nat.sub_zero, show base p (loss ζ) 0 = loss ζ from ite_eq_left rfl]
      by_cases h1 : ζ = 1
      · apply (gv_le hD hn2').trans
        rw [he2, loss_eq h1, mul_comm D]
        have hub := s.choose_upper (Nat.zero_le r) (show p^0 ∣ 2 by simp) s.pr
        rw [Nat.sub_zero] at hub
        gcongr
      · obtain ⟨hc,hv⟩ := s.tri_c_vp hz h1
        apply (gv_le hD hc).trans
        rw [hv, loss_ne h1, mul_comm]
    · have hpow : 2 ≤ p ^ k := one_lt_pow₀ s.prime.one_lt h0
      obtain ⟨hc,hv⟩ := tri_h_vp hζ hpow ((Nat.pow_le_pow_right s.prime.pos hk).trans s.bound)
      apply (gv_le hD hc).trans
      rw [hv, s.choose_eq (Nat.pos_of_ne_zero h0) hk, mul_comm, base, ite_eq_right h0]
  · have hne : taylor ζ (tri (PadicAlgCl p) n) ≠ 0 := by
      intro h; exact hn2' (by rw [h, coeff_zero])
    obtain ⟨j,hj,he⟩ := gv_eq hD hne
    rw [he]
    have hb := budget_le_linear s.prime.two_le (loss_le ζ) D s.hr
    by_cases h0 : j = 0
    · subst j
      have h1 : ζ ≠ 1 := fun h => hj (by rw [s.tri_c hz, h, sub_self, mul_zero])
      rw [(s.tri_c_vp hz h1).2, mul_comm D]
      rw [loss_ne h1] at hb ⊢
      exact hb
    by_cases h1 : j = 1
    · subst j
      obtain ⟨h1,hv⟩ := s.tri_l_vp hz hj
      rw [loss_ne h1] at hb ⊢
      apply hb.trans
      rw [mul_comm D]
      exact add_le_add (mul_le_mul_of_nonneg_right hv hD.le) (by norm_num)
    have hj2 : 2 ≤ j := by omega
    have hjn : j ≤ n+1 := by
      by_contra! hh
      exact hj (by rw [tri_coeff n _ hj2, Nat.choose_eq_zero_of_lt hh, Nat.cast_zero, mul_zero])
    rw [(tri_h_vp hζ hj2 hjn).2]
    exact s.budget_choose (loss_le ζ) hD hj2 hjn

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Finset

section
variable {ι : Type*}

def transform (A : Finset ι) (b v : ι → ℝ) (D : ℝ) :=
  ∑ x ∈ A, min (b x) (D * v x)

def shell (A : Finset ι) (v : ι → ℝ) (D : ℝ) := A.filter fun x => D * v x = 1

lemma shell_mem {A : Finset ι} {v : ι → ℝ} {D : ℝ} {x : ι} :
    x ∈ shell A v D ↔ x ∈ A ∧ D * v x = 1 := mem_filter

lemma kink (b v D : ℝ) (hv : 0 ≤ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < c →
      2 * min b (D*v) - min b ((D-ε)*v) - min b ((D+ε)*v) =
        ε * if D*v = b then v else 0 := by
  rcases lt_trichotomy (D*v) b with h|h|h
  · refine ⟨(b-D*v)/(v+1), div_pos (by linarith) (by linarith), ?_⟩
    intro ε hε hle
    rw [lt_div_iff₀ (by linarith : 0 < v+1)] at hle
    rw [min_eq_right h.le, min_eq_right (by nlinarith), min_eq_right (by nlinarith),
      ite_eq_right h.ne]
    ring
  · refine ⟨1, one_pos, ?_⟩
    intro ε hε _
    rw [min_eq_right h.le, min_eq_right (by nlinarith), min_eq_left (by nlinarith),
      ite_eq_left h, ← h]
    ring
  · refine ⟨(D*v-b)/(v+1), div_pos (by linarith) (by linarith), ?_⟩
    intro ε hε hle
    rw [lt_div_iff₀ (by linarith : 0 < v+1)] at hle
    rw [min_eq_left h.le, min_eq_left (by nlinarith), min_eq_left (by nlinarith),
      ite_eq_right h.ne']
    ring

lemma curve (A : Finset ι) (b v : ι → ℝ) (D : ℝ) (hv : ∀ x ∈ A, 0 ≤ v x) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < c →
      2 * transform A b v D - transform A b v (D-ε) - transform A b v (D+ε) =
        ε * ∑ x ∈ A, if D*v x = b x then v x else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp [transform]⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc,he⟩ := ih (fun x hx => hv x (mem_insert_of_mem hx))
    obtain ⟨d,hd,hf⟩ := kink (b a) (v a) D (hv a (mem_insert_self _ _))
    refine ⟨min c d, lt_min hc hd, ?_⟩
    intro ε hε heps
    specialize he ε hε (lt_min_iff.mp heps).1
    specialize hf ε hε (lt_min_iff.mp heps).2
    unfold transform at he ⊢
    rw [sum_insert ha, sum_insert ha, sum_insert ha, sum_insert ha]
    linear_combination he + hf

structure Spectrum (A : Finset ι) (v : ι → ℝ) (p δ r : ℕ) : Prop where
  nonneg : ∀ x ∈ A, 0 ≤ v x
  eq : ∀ D : ℝ, 0 < D →
    transform A (fun _ => 1) v D =
      transform (range r) (fun i => width p δ i) (fun _ => 1) D

variable {A B : Finset ι} {v : ι → ℝ} {p δ r : ℕ} {D : ℝ}

lemma Spectrum.mass (s : Spectrum A v p δ r) (hD : 0 < D) :
    ∑ x ∈ shell A v D, v x =
      ((range r).filter fun i => D = (width p δ i : ℝ)).card := by
  obtain ⟨c,hc,he⟩ := curve A (fun _ => 1) v D s.nonneg
  obtain ⟨d,hd,hf⟩ := curve (range r) (fun i => width p δ i) (fun _ => 1) D
    (fun _ _ => zero_le_one)
  obtain ⟨ε,hε,heps⟩ := exists_between (lt_min hD (lt_min hc hd))
  obtain ⟨h0,h1⟩ := lt_min_iff.mp heps
  specialize he ε hε (lt_min_iff.mp h1).1
  specialize hf ε hε (lt_min_iff.mp h1).2
  rw [s.eq D hD, s.eq (D-ε) (sub_pos.mpr h0), s.eq (D+ε) (by linarith)] at he
  have h := mul_left_cancel₀ hε.ne' (he.symm.trans hf)
  simp only [mul_one, ← sum_filter, sum_const, nsmul_eq_mul] at h
  simpa only [shell, mul_one] using h

lemma Spectrum.card (s : Spectrum A v p δ r) (hD : 0 < D) :
    ((shell A v D).card : ℝ) =
      D * ((range r).filter fun i => D = (width p δ i : ℝ)).card := by
  rw [← s.mass hD, Finset.mul_sum]
  have he : ∑ x ∈ shell A v D, D * v x = ∑ _x ∈ shell A v D, (1:ℝ) :=
    sum_congr rfl fun _ hx => (shell_mem.mp hx).2
  rw [he]
  simp

lemma Spectrum.capture (s : Spectrum A v p δ r) {x : ι} (hx : x ∈ A) (hv : 0 < v x) :
    ∃ i < r, (width p δ i : ℝ) * v x = 1 := by
  have hD : 0 < (v x)⁻¹ := inv_pos.mpr hv
  have hm : x ∈ shell A v (v x)⁻¹ := shell_mem.mpr ⟨hx,inv_mul_cancel₀ hv.ne'⟩
  have hpos : 0 < ((shell A v (v x)⁻¹).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,hm⟩)
  rw [s.card hD] at hpos
  have hpos' := pos_of_mul_pos_right hpos hD.le
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hpos')
  rw [mem_filter, mem_range] at hi
  exact ⟨i, hi.1, by rw [← hi.2, inv_mul_cancel₀ hv.ne']⟩

lemma Spectrum.threshold (s : Spectrum A v p δ r) {x : ι} (hx : x ∈ A) (j : ℕ)
    (h : (j:ℝ) * v x < 1) : (↑(j+1 : ℕ) : ℝ) * v x ≤ 1 := by
  rcases (s.nonneg x hx).eq_or_lt with hz|hp
  · rw [← hz, mul_zero]; exact zero_le_one
  obtain ⟨i,_,he⟩ := s.capture hx hp
  have hlt := lt_of_mul_lt_mul_right (h.trans_eq he.symm) hp.le
  have hlt' : j < width p δ i := by exact_mod_cast hlt
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt') hp.le).trans_eq he

def IntegralCuts (B : Finset ι) (v : ι → ℝ) : Prop :=
  ∀ j : ℕ, ∃ k : ℕ, transform B (fun _ => 1) v j = k

lemma Spectrum.increment (s : Spectrum A v p δ r) (hb : B ⊆ A) (j : ℕ) :
    transform B (fun _ => 1) v (↑(j+1:ℕ)) - transform B (fun _ => 1) v j =
      ∑ x ∈ B, if (j:ℝ) * v x < 1 then v x else 0 := by
  rw [transform, transform, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases h : (j:ℝ)*v x < 1
  · rw [min_eq_right (s.threshold (hb hx) j h), min_eq_right h.le, ite_eq_left h, Nat.cast_succ]
    ring
  · have h' := le_of_not_gt h
    have hv := s.nonneg x (hb hx)
    have h1 : 1 ≤ (↑(j+1:ℕ):ℝ)*v x := h'.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ _)) hv)
    rw [min_eq_left h1, min_eq_left h', ite_eq_right h, sub_self]

lemma Spectrum.shell_sum (s : Spectrum A v p δ r) (hb : B ⊆ A) (j : ℕ) :
    ∑ x ∈ shell B v (↑(j+1 : ℕ)), v x =
      (transform B (fun _ => 1) v (↑(j+1:ℕ)) - transform B (fun _ => 1) v j) -
      (transform B (fun _ => 1) v (↑(j+1+1:ℕ)) - transform B (fun _ => 1) v (↑(j+1:ℕ))) := by
  rw [s.increment hb, s.increment hb, ← sum_sub_distrib, shell, sum_filter]
  apply sum_congr rfl
  intro x hx
  have hv := s.nonneg x (hb hx)
  by_cases hj : (j:ℝ)*v x < 1
  · rw [ite_eq_left hj]
    rcases (s.threshold (hb hx) j hj).eq_or_lt with he|he
    · rw [ite_eq_left he, ite_eq_right he.not_lt, sub_zero]
    · rw [ite_eq_right he.ne, ite_eq_left he, sub_self]
  · have h1 : 1 < (↑(j+1:ℕ):ℝ)*v x := by
      have hv' : 0 < v x := lt_of_le_of_ne hv (by intro e; simp [← e] at hj)
      rw [Nat.cast_succ]; nlinarith
    rw [ite_eq_right hj, ite_eq_right h1.ne', ite_eq_right h1.not_gt, sub_zero]

lemma Spectrum.whole (s : Spectrum A v p δ r) (hb : B ⊆ A) (hI : IntegralCuts B v)
    {j : ℕ} (hj : 0 < j) : j ∣ (shell B v j).card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have h := s.shell_sum hb k
  obtain ⟨a,ha⟩ := hI k
  obtain ⟨b,hb'⟩ := hI (k+1)
  obtain ⟨c,hc⟩ := hI (k+1+1)
  rw [ha,hb',hc] at h
  have hn : 0 ≤ ∑ x ∈ shell B v (↑(k+1:ℕ)), v x :=
    sum_nonneg fun _ hx => s.nonneg _ (hb (shell_mem.mp hx).1)
  have hle : a+c ≤ b+b := by
    have hh : (a:ℝ)+c ≤ (b:ℝ)+b := by linarith
    exact_mod_cast hh
  have he : ∑ x ∈ shell B v (↑(k+1:ℕ)), v x = (↑(b+b-(a+c):ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_add b b, Nat.cast_add a c]; linarith
  have hc' : ((shell B v (↑(k+1:ℕ))).card : ℝ) =
      (↑(k+1:ℕ):ℝ) * (↑(b+b-(a+c):ℕ):ℝ) := by
    rw [← he, mul_sum]
    have h' : ∑ x ∈ shell B v (↑(k+1:ℕ)), (↑(k+1:ℕ):ℝ) * v x =
        ∑ _x ∈ shell B v (↑(k+1:ℕ)), (1:ℝ) := sum_congr rfl fun _ hx => (shell_mem.mp hx).2
    rw [h']; simp
  refine ⟨b+b-(a+c), ?_⟩
  exact_mod_cast hc'
end
end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

structure SplitAt (n : ℕ) (A B : Finset K) : Prop where
  disj : Disjoint A B
  fact : tri K n = (X - C 1)^2 * (linProd A * linProd B)
  aone : (1 : K) ∉ A
  bone : (1 : K) ∉ B
  apoly : ∃ G : ℤ[X], G.map (algebraMap ℤ K) = linProd A
  bpoly : ∃ H : ℤ[X], H.map (algebraMap ℤ K) = linProd B

variable {n : ℕ} {A B : Finset K}

lemma SplitAt.swap (h : SplitAt n A B) : SplitAt n B A :=
  ⟨h.disj.symm, by rw [h.fact, mul_comm (linProd A)], h.bone, h.aone, h.bpoly, h.apoly⟩

lemma linProd_eval (s : Finset K) (x : K) :
    eval x (linProd s) = ∏ y ∈ s, (x - y) := by
  simp [linProd, eval_prod]

lemma linProd_zero {s : Finset K} {x : K} (hx : x ∈ s) : eval x (linProd s) = 0 := by
  rw [linProd_eval]
  exact prod_eq_zero hx (sub_self _)

lemma linProd_nz {s : Finset K} {x : K} (hx : x ∉ s) : eval x (linProd s) ≠ 0 := by
  rw [linProd_eval]
  exact prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (by rintro rfl; contradiction)

lemma SplitAt.root (h : SplitAt n A B) {x : K} (hx : x ∈ A) :
    x^(n+1) = ((n:K)+1)*x - n := by
  have e : eval x (tri K n) = 0 := by
    rw [h.fact, eval_mul, eval_mul, linProd_zero hx]; ring
  rw [tri_eval] at e
  linear_combination e

lemma SplitAt.root_nz [CharZero K] (h : SplitAt n A B) (hn : 0 < n)
    {x : K} (hx : x ∈ A) : x ≠ 0 := by
  intro he
  have e := h.root hx
  rw [he,zero_pow (by omega : n+1 ≠ 0), mul_zero, zero_sub, eq_neg_iff_add_eq_zero,
    zero_add, Nat.cast_eq_zero] at e
  omega

lemma SplitAt.deriv (h : SplitAt n A B) {x : K} (hx : x ∈ A) :
    x * eval x (derivative (tri K n)) = n*((n:K)+1)*(x-1) := by
  rw [tri_deriv]
  linear_combination ((n:K)+1) * h.root hx

lemma SplitAt.deriv_fact (h : SplitAt n A B) {x : K} (hx : x ∈ A) :
    eval x (derivative (tri K n)) =
      (x-1)^2 * (eval x (derivative (linProd A)) * eval x (linProd B)) := by
  rw [h.fact, derivative_mul, derivative_mul]
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, linProd_zero hx]
  ring

variable {p m r : ℕ} [hp : Fact p.Prime]
variable {A B : Finset (PadicAlgCl p)} {x ζ : PadicAlgCl p}

lemma SplitAt.norm_le (h : SplitAt n A B) (hn : 0 < n) (hx : x ∈ A) :
    ‖x‖ ≤ 1 := by
  by_contra! he
  have hlt : ‖x‖ < ‖x^(n+1)‖ := by
    rw [norm_pow]
    simpa only [pow_one] using pow_lt_pow_right₀ he (by omega : 1 < n+1)
  rw [h.root hx] at hlt
  have hm : ‖(n:PadicAlgCl p)+1‖ ≤ 1 := by
    rw [← Nat.cast_succ]; exact IsUltrametricDist.norm_natCast_le_one _ _
  exact hlt.not_ge ((norm_sub _ _).trans (max_le
    (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hm)
    ((IsUltrametricDist.norm_natCast_le_one _ _).trans he.le)))

lemma SplitAt.not_center (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    ζ ∉ A := by
  by_cases h1 : ζ = 1
  · rw [h1]; exact h.aone
  intro ha
  have hh := (s.tri_c_vp hz h1).1
  rw [tri_const] at hh
  apply hh
  rw [h.root ha]; ring

lemma gv_onefactor (ζ : PadicAlgCl p) (s : Shape p n r m) (hz : ζ^m = 1)
    {D : ℝ} (hD : 0 < D) :
    gv D (taylor ζ ((X - C 1)^2)) = loss ζ := by
  rw [pow_two, taylor_mul, gv_mul _ (tay_ne _ (monic_X_sub_C _).ne_zero)
    (tay_ne _ (monic_X_sub_C _).ne_zero)]
  by_cases h1 : ζ = 1
  · rw [loss_eq h1, h1, taylor_X_sub_C]
    have he : gv D (X : (PadicAlgCl p)[X]) = 1 := by
      have h := gn_linear D (0 : PadicAlgCl p)
      rw [map_zero, add_zero, norm_zero, max_eq_left (scale_pos p D).le] at h
      rw [gv, h, lg_scale hD]
    rw [he]; norm_num
  rw [map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub, gv_linear hD (sub_ne_zero.mpr h1),
    vp_eq_zero ((norm_sub_rev _ _).trans (unity_separation s.hm s.cop hz h1)), loss_ne h1]
  norm_num

lemma SplitAt.spec (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    Spectrum (A ∪ B) (fun x => vp (x-ζ)) p (loss ζ) r := by
  classical
  have hn : 0 < n := by have := s.bound; have := s.pr; omega
  constructor
  · intro x hx
    have hle : ‖x‖ ≤ 1 := (mem_union.mp hx).elim (h.norm_le hn) (h.swap.norm_le hn)
    exact vp_nonneg ((norm_sub _ _).trans (max_le hle (norm_unity s.hm.ne' hz).le))
  intro D hD
  have e := s.gv_tri hz hD
  rw [h.fact, taylor_mul, gv_mul _ (tay_ne _ (pow_ne_zero _ (monic_X_sub_C _).ne_zero))
    (tay_ne _ (mul_ne_zero (linProd_monic A).ne_zero (linProd_monic B).ne_zero)),
    gv_onefactor ζ s hz hD, taylor_mul,
    gv_mul _ (tay_ne _ (linProd_monic A).ne_zero) (tay_ne _ (linProd_monic B).ne_zero),
    gv_prod hD A (h.not_center s hz), gv_prod hD B (h.swap.not_center s hz), budget] at e
  rw [transform, transform, sum_union h.disj]
  change clipped A ζ D + clipped B ζ D = _
  rw [add_left_cancel e]
  simp only [mul_one, min_comm D]

lemma SplitAt.cuts (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    IntegralCuts A (fun x => vp (x-ζ)) := by
  obtain ⟨G,hG⟩ := h.apoly
  exact clipped_integer s.hm s.cop hz (h.not_center s hz) hG

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Finset
open scoped Classical

variable {ι : Type*}

def patch (A : Finset ι) (v : ι → ℝ) := A.filter fun x => 0 < v x

lemma patch_mem {A : Finset ι} {v : ι → ℝ} {x : ι} :
    x ∈ patch A v ↔ x ∈ A ∧ 0 < v x := mem_filter

lemma patch_sub (A : Finset ι) (v : ι → ℝ) : patch A v ⊆ A := filter_subset _ _

def charge (v : ι → ℝ) (A B : Finset ι) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, min (v x) (v y)

lemma charge_swap (v : ι → ℝ) (A B : Finset ι) : charge v A B = charge v B A := by
  rw [charge, charge, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => min_comm _ _

structure Stack (v : ι → ℝ) (p δ r : ℕ) (A B : Finset ι) : Prop where
  disj : Disjoint A B
  pos : ∀ x ∈ A ∪ B, 0 < v x
  spec : Spectrum (A ∪ B) v p δ r
  ca : IntegralCuts A v
  cb : IntegralCuts B v

variable {v : ι → ℝ} {p δ r : ℕ} {A B U : Finset ι}

lemma patch_transform (A : Finset ι) (v : ι → ℝ) (hn : ∀ x ∈ A, 0 ≤ v x) (D : ℝ) :
    transform (patch A v) (fun _ => 1) v D = transform A (fun _ => 1) v D := by
  apply sum_subset (patch_sub _ _)
  intro x hx hx'
  have hv := (hn x hx).eq_of_not_lt (fun h => hx' (patch_mem.mpr ⟨hx,h⟩))
  simp [← hv]

lemma Spectrum.stack (s : Spectrum (A ∪ B) v p δ r) (hd : Disjoint A B)
    (ca : IntegralCuts A v) (cb : IntegralCuts B v) :
    Stack v p δ r (patch A v) (patch B v) := by
  have hpatch : patch A v ∪ patch B v = patch (A ∪ B) v := by
    unfold patch; rw [filter_union]
  refine ⟨hd.mono (patch_sub _ _) (patch_sub _ _), ?_, ?_, ?_, ?_⟩
  · rw [hpatch]; exact fun _ hx => (patch_mem.mp hx).2
  · rw [hpatch]
    exact ⟨fun _ hx => (patch_mem.mp hx).2.le, fun D hD => by
      rw [patch_transform _ _ s.nonneg, s.eq D hD]⟩
  · intro j
    rw [patch_transform _ _ (fun _ hx => s.nonneg _ (mem_union_left _ hx))]
    exact ca j
  · intro j
    rw [patch_transform _ _ (fun _ hx => s.nonneg _ (mem_union_right _ hx))]
    exact cb j

lemma Stack.swap (s : Stack v p δ r A B) : Stack v p δ r B A :=
  ⟨s.disj.symm, by rw [union_comm]; exact s.pos, by rw [union_comm]; exact s.spec, s.cb, s.ca⟩

lemma transform_diff (hU : U ⊆ A) (D : ℝ) :
    transform (A \ U) (fun _ => 1) v D + transform U (fun _ => 1) v D =
      transform A (fun _ => 1) v D := sum_sdiff hU

lemma transform_shell {w : ℕ} (hs : U ⊆ shell A v w)
    (hc : U.card = w) {D : ℝ} (hD : 0 ≤ D) :
    transform U (fun _ => 1) v D = min (w:ℝ) D := by
  by_cases hw : w = 0
  · rw [hw] at hc
    rw [card_eq_zero.mp hc, hw, Nat.cast_zero, min_eq_left hD]
    simp [transform]
  have hw0 : 0 < (w:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
  apply mul_left_cancel₀ hw0.ne'
  rw [transform, mul_sum]
  have he : ∑ x ∈ U, (w:ℝ) * min 1 (D * v x) = ∑ _x ∈ U, min (w:ℝ) D := by
    apply sum_congr rfl
    intro x hx
    rw [mul_min_of_nonneg _ _ hw0.le, mul_one, mul_left_comm, (shell_mem.mp (hs hx)).2, mul_one]
  rw [he, sum_const, nsmul_eq_mul, hc]

lemma Stack.peel (s : Stack v p δ (r+1) A B) (hs : U ⊆ shell A v (width p δ r))
    (hc : U.card = width p δ r) : Stack v p δ r (A \ U) B := by
  have hU : U ⊆ A := fun _ hx => (shell_mem.mp (hs hx)).1
  have hd : Disjoint (A \ U) B := s.disj.mono_left sdiff_subset
  have hsub : A \ U ∪ B ⊆ A ∪ B := union_subset_union sdiff_subset (Subset.refl _)
  refine ⟨hd, fun _ hx => s.pos _ (hsub hx),
    ⟨fun _ hx => s.spec.nonneg _ (hsub hx), ?_⟩, ?_, s.cb⟩
  · intro D hD
    have he := s.spec.eq D hD
    have he' := transform_diff (v := v) hU D
    rw [transform_shell hs hc hD.le] at he'
    unfold transform at he he' ⊢
    rw [sum_union s.disj, sum_range_succ, mul_one] at he
    rw [sum_union hd]
    linarith
  · intro j
    have he := transform_diff (v := v) hU j
    obtain ⟨k,hk⟩ := s.ca j
    rw [hk, transform_shell hs hc (Nat.cast_nonneg _), ← Nat.cast_min] at he
    have hnon : 0 ≤ transform (A \ U) (fun _ => 1) v j := by
      apply sum_nonneg
      intro x hx
      exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _)
        (s.spec.nonneg _ (mem_union_left _ (mem_sdiff.mp hx).1)))
    have hle : min (width p δ r) j ≤ k := Nat.cast_le.mp (by linarith :
      (↑(min (width p δ r) j) : ℝ) ≤ k)
    refine ⟨k-min (width p δ r) j, ?_⟩
    rw [Nat.cast_sub hle]
    linarith

lemma Stack.pick (s : Stack v p δ (r+1) A B) :
    (∃ U ⊆ shell A v (width p δ r), U.card = width p δ r) ∨
    (∃ U ⊆ shell B v (width p δ r), U.card = width p δ r) := by
  let w := width p δ r
  by_cases hw : w = 0
  · exact Or.inl ⟨∅, empty_subset _, hw.symm⟩
  have hpos := Nat.pos_of_ne_zero hw
  have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hpos
  have hcnt : 0 < ((range (r+1)).filter fun i => (w:ℝ) = (width p δ i:ℝ)).card :=
    card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self r),rfl⟩⟩
  have htotal : 0 < ((shell (A ∪ B) v w).card:ℝ) := by
    rw [s.spec.card hw']; exact mul_pos hw' (Nat.cast_pos.mpr hcnt)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp htotal)
  obtain ⟨hx,hv⟩ := shell_mem.mp hx
  rcases mem_union.mp hx with hx | hx
  · left
    have hd := s.spec.whole (subset_union_left (s₁ := A) (s₂ := B)) s.ca hpos
    exact exists_subset_card_eq (Nat.le_of_dvd
      (card_pos.mpr ⟨x,shell_mem.mpr ⟨hx,hv⟩⟩) hd)
  · right
    have hd := s.spec.whole (subset_union_right (s₁ := A) (s₂ := B)) s.cb hpos
    exact exists_subset_card_eq (Nat.le_of_dvd
      (card_pos.mpr ⟨x,shell_mem.mpr ⟨hx,hv⟩⟩) hd)

lemma charge_peel {w : ℕ} (hs : U ⊆ shell A v w) (hc : U.card = w) (B : Finset ι) :
    charge v A B ≤ charge v (A \ U) B + B.card := by
  have hU : U ⊆ A := fun _ hx => (shell_mem.mp (hs hx)).1
  unfold charge
  rw [← sum_sdiff hU]
  apply add_le_add le_rfl
  rw [sum_comm]
  calc
    _ ≤ ∑ _y ∈ B, (1:ℝ) := by
      apply sum_le_sum
      intro y _
      apply (sum_le_sum (s := U) (fun x _ => min_le_left (v x) (v y))).trans
      by_cases hw : w = 0
      · rw [card_eq_zero.mp (hc.trans hw)]; simp
      have hp : 0 < (w:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
      apply le_of_mul_le_mul_left _ hp
      rw [mul_sum]
      have he : ∑ x ∈ U, (w:ℝ) * v x = ∑ _x ∈ U, (1:ℝ) :=
        sum_congr rfl fun _ hx => (shell_mem.mp (hs hx)).2
      rw [he]; simp [hc]
    _ = _ := by simp

def cap (p δ : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | r+2 => p^(r+1) - δ + cap p δ r

lemma cap_rec (p δ r : ℕ) :
    cap p δ (r+1) = base p δ r - δ + cap p δ (r-1) := by
  cases r <;> simp [base,cap]

structure Bound (v : ι → ℝ) (p δ r : ℕ) (A B : Finset ι) : Prop where
  size : A.card + B.card + δ = base p δ r
  full : charge v A B ≤ cap p δ r
  left : charge v A B ≤ (cap p δ (r-1):ℝ) + A.card
  right : charge v A B ≤ (cap p δ (r-1):ℝ) + B.card

lemma Bound.swap (b : Bound v p δ r A B) : Bound v p δ r B A := by
  refine ⟨by rw [add_comm B.card]; exact b.size, ?_, ?_, ?_⟩
  · rw [charge_swap]; exact b.full
  · rw [charge_swap]; exact b.right
  · rw [charge_swap]; exact b.left

lemma Bound.step (hp : 2 ≤ p) (hδ : δ ≤ 2) (hs : U ⊆ shell A v (width p δ r))
    (hc : U.card = width p δ r) (b : Bound v p δ r (A \ U) B) :
    Bound v p δ (r+1) A B := by
  have hU : U ⊆ A := fun _ hx => (shell_mem.mp (hs hx)).1
  have hsize : (A \ U).card + U.card = A.card :=
    (card_sdiff_of_subset hU).symm ▸ Nat.sub_add_cancel (card_le_card hU)
  have hdom : base p δ r ≤ δ + width p δ r := by
    cases r with
    | zero => simp [base]
    | succ r =>
      rw [width_succ, show base p δ (r+1) = p^(r+1) by simp [base]]
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < p-1)).trans (Nat.le_add_left _ _)
  have bs := b.size
  have hle : B.card ≤ A.card := by omega
  have he := charge_peel hs hc B
  have ht := he.trans (add_le_add b.full (le_refl _))
  constructor
  · rw [← base_next hp hδ]; omega
  · apply he.trans
    rw [cap_rec, Nat.cast_add, Nat.cast_sub (by omega : δ ≤ base p δ r)]
    have he' : ((A \ U).card:ℝ) + B.card + δ = base p δ r := by exact_mod_cast bs
    linarith [b.left]
  · rw [Nat.add_sub_cancel]; exact ht.trans (by gcongr)
  · rw [Nat.add_sub_cancel]; exact ht

lemma Stack.bound (hp : 2 ≤ p) (hδ : δ ≤ 2) (s : Stack v p δ r A B) :
    Bound v p δ r A B := by
  induction r generalizing A B with
  | zero =>
    have hnone : A ∪ B = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨i,hi,_⟩ := s.spec.capture hx (s.pos x hx)
      omega
    obtain ⟨rfl,rfl⟩ := union_eq_empty.mp hnone
    constructor <;> simp [base,cap,charge]
  | succ r ih =>
    rcases s.pick with ⟨U,hU,hc⟩ | ⟨U,hU,hc⟩
    · exact (ih (s.peel hU hc)).step hp hδ hU hc
    · exact ((ih (s.swap.peel hU hc)).step hp hδ hU hc).swap

lemma Stack.dvd_size (hp : 2 ≤ p) (hz : δ = 0) (s : Stack v p δ r A B) : p ∣ A.card := by
  subst δ
  induction r generalizing A B with
  | zero =>
    have h := (s.bound hp (by omega)).size
    simp [base] at h
    simp [h.1]
  | succ r ih =>
    rcases s.pick with ⟨U,hU,hc⟩ | ⟨U,hU,hc⟩
    · have hsub : U ⊆ A := fun _ hx => (shell_mem.mp (hU hx)).1
      have hsize : (A \ U).card + U.card = A.card := by
        rw [card_sdiff_of_subset hsub, Nat.sub_add_cancel (card_le_card hsub)]
      rw [← hsize]
      apply dvd_add (ih (s.peel hU hc))
      rw [hc]
      cases r with
      | zero => simp [width]
      | succ r => rw [width_succ]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    · exact ih (s.swap.peel hU hc).swap

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {p δ n r m : ℕ}

lemma repeated_width (hp : 2 ≤ p) {i j : ℕ} (hij : i < j)
    (he : width p δ i = width p δ j) : p = 2 ∧ δ = 0 ∧ width p δ i = 2 := by
  have hle := (width_mono hp δ hij).trans_eq he.symm
  cases i with
  | zero =>
    rw [width_zero, width_succ, pow_one] at hle
    have hp2 : p = 2 := by
      by_contra! hn
      have hh : p * 2 ≤ p * (p-1) := Nat.mul_le_mul_left _ (by omega)
      omega
    subst p
    rw [width_zero]
    omega
  | succ i =>
    rw [width_succ,width_succ] at hle
    exact False.elim ((Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp
      (Nat.lt_succ_self (i+1))) (by omega : 0 < p-1)).not_ge hle)

lemma Stack.collision {ι : Type*} {A B : Finset ι} {v : ι → ℝ} (s : Stack v p δ r A B)
    (hp : 2 ≤ p) {x y : ι} (hx : x ∈ A) (hy : y ∈ B) (he : v x = v y) :
    p = 2 ∧ δ = 0 ∧ 2 * v x = 1 := by
  obtain ⟨i,_,hi⟩ := s.spec.capture (mem_union_left B hx) (s.pos x (mem_union_left B hx))
  let w := width p δ i
  have h0 : w ≠ 0 := by intro h; change (w:ℝ) * v x = 1 at hi; simp [h] at hi
  have hw := Nat.pos_of_ne_zero h0
  have hA : w ≤ (shell A v w).card := by
    apply Nat.le_of_dvd (card_pos.mpr ⟨x,shell_mem.mpr ⟨hx,hi⟩⟩)
    exact s.spec.whole subset_union_left s.ca hw
  have hB : w ≤ (shell B v w).card := by
    apply Nat.le_of_dvd (card_pos.mpr ⟨y,shell_mem.mpr ⟨hy,by rw [← he]; exact hi⟩⟩)
    exact s.spec.whole subset_union_right s.cb hw
  have hs := s.spec.card (Nat.cast_pos.mpr hw : 0 < (w:ℝ))
  have hu : shell (A ∪ B) v w = shell A v w ∪ shell B v w := filter_union _ _ _
  rw [hu, card_union_of_disjoint
    (show Disjoint (shell A v w) (shell B v w) from s.disj.mono (filter_subset _ _) (filter_subset _ _))] at hs
  have hm : 1 < ((range r).filter fun i => (w:ℝ) = (width p δ i:ℝ)).card := by
    by_contra! h
    have hu' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg w : 0 ≤ (w:ℝ))
    push_cast at hs hu'
    have hA' : (w:ℝ) ≤ (shell A v w).card := by exact_mod_cast hA
    have hB' : (w:ℝ) ≤ (shell B v w).card := by exact_mod_cast hB
    have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
    linarith
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hm
  have ea := Nat.cast_injective (R := ℝ) (mem_filter.mp ha).2
  have eb := Nat.cast_injective (R := ℝ) (mem_filter.mp hb).2
  have hd : p = 2 ∧ δ = 0 ∧ w = 2 := by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [ea]; exact repeated_width hp h (ea.symm.trans eb)
    · rw [eb]; exact repeated_width hp h (eb.symm.trans ea)
  change (w:ℝ) * v x = 1 at hi
  rw [hd.2.2, Nat.cast_ofNat] at hi
  exact ⟨hd.1,hd.2.1,hi⟩

variable [hp : Fact p.Prime]

lemma vp_prod {ι : Type*} (A : Finset ι) (f : ι → PadicAlgCl p) (hn : ∀ x ∈ A, f x ≠ 0) :
    vp (∏ x ∈ A, f x) = ∑ x ∈ A, vp (f x) := by
  induction A using Finset.induction_on with
  | empty => simp [vp]
  | @insert x A hx ih =>
    have h1 := hn x (mem_insert_self _ _)
    have h2 := fun y hy => hn y (mem_insert_of_mem hy)
    rw [prod_insert hx, sum_insert hx, vp_mul h1 (prod_ne_zero_iff.mpr h2), ih h2]

lemma vp_le_norm {x y : PadicAlgCl p} (hy : y ≠ 0) (h : ‖y‖ ≤ ‖x‖) : vp x ≤ vp y := by
  rcases h.eq_or_lt with he|hl
  · simp [vp,he]
  exact (vp_lt hy hl).le

lemma vp_deriv_eval (P : (PadicAlgCl p)[X]) {z : PadicAlgCl p} (hz : z ≠ 0)
    (he : eval z (derivative P) ≠ 0) :
    ∃ j : ℕ, P.coeff (j+1) ≠ 0 ∧
      vp (P.coeff (j+1)) + (j+1).factorization p + (j:ℝ)*vp z ≤ vp (eval z (derivative P)) := by
  obtain ⟨j,_,hj⟩ := (PadicAlgCl.isNonarchimedean p).finset_image_add_of_nonempty
    (fun i => (derivative P).coeff i * z^i)
    (nonempty_range_add_one (n := (derivative P).natDegree))
  rw [← eval_eq_sum_range, coeff_derivative, ← Nat.cast_succ] at hj
  have hne := norm_pos_iff.mp ((norm_pos_iff.mpr he).trans_le hj)
  have h0 := left_ne_zero_of_mul hne
  have hc := left_ne_zero_of_mul h0
  refine ⟨j,hc,?_⟩
  have h := vp_le_norm he hj
  rw [vp_mul h0 (pow_ne_zero _ hz), vp_mul hc (right_ne_zero_of_mul h0), vp_pow, vp_nat] at h
  exact h

lemma deriv_even (hp2 : p = 2) {P : (PadicAlgCl p)[X]} {a : ℕ}
    (hg : gv 2 P = 2*(a:ℝ)) (hc : ∀ i : ℕ, P.coeff i ≠ 0 → ∃ k : ℕ, vp (P.coeff i) = k)
    {z : PadicAlgCl p} (hz : z ≠ 0) (hv : 2*vp z = 1) (he : eval z (derivative P) ≠ 0) :
    (a:ℝ) ≤ vp (eval z (derivative P)) := by
  obtain ⟨j,hj,hj'⟩ := vp_deriv_eval P hz he
  apply le_trans _ hj'
  obtain ⟨k,hk⟩ := hc _ hj
  have h := gv_le (by norm_num : (0:ℝ) < 2) hj
  rw [hg,hk] at h
  have h' : 2*a ≤ 2*k+(j+1) := by exact_mod_cast h
  have h'' : 2*a ≤ 2*k+2*(j+1).factorization p+j := by
    by_cases hd : p ∣ j+1
    · have : 0 < (j+1).factorization p := hp.out.factorization_pos_of_dvd (Nat.succ_ne_zero j) hd
      omega
    · rw [hp2] at hd; omega
  rw [hk]
  have h''' : 2*(a:ℝ) ≤ 2*k+2*((j+1).factorization p:ℝ)+j := by exact_mod_cast h''
  nlinarith

lemma SplitAt.deriv_unit (s : Shape p n r m) {A B : Finset (PadicAlgCl p)}
    (h : SplitAt n A B) {x : PadicAlgCl p} (hx : x ∈ A)
    (hx0 : ‖x‖ = 1) (hx1 : ‖x-1‖ = 1) :
    eval x (derivative (linProd A)) ≠ 0 ∧
    vp (eval x (derivative (linProd A))) + vp (eval x (linProd B)) = r := by
  have hn : 0 < n := by have := s.bound; have := s.pr; omega
  have hn0 : (n : PadicAlgCl p) ≠ 0 := by exact_mod_cast hn.ne'
  have hnp : (n : PadicAlgCl p) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_ne_zero n
  have hm : (x-1) ≠ 0 := norm_ne_zero_iff.mp (hx1.trans_ne one_ne_zero)
  have hpv : vp ((n:PadicAlgCl p)*((n:PadicAlgCl p)+1)) = r := by
    have hmul := vp_nat_product r s.hm s.cop
    rw [vp_mul hn0 hnp]
    rcases s.eq with he|he
    · have hd : p ∣ n+1 := he.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ s.hr.ne') _
      have hcop : p.Coprime n := hp.out.coprime_iff_not_dvd.mpr fun h' =>
        hp.out.not_dvd_one ((Nat.dvd_add_iff_right h').mpr hd)
      rw [vp_nat_cop hcop, zero_add, ← Nat.cast_succ, Nat.succ_eq_add_one, he, Nat.cast_mul, Nat.cast_pow, hmul]
    · have hd : p ∣ n := he.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ s.hr.ne') _
      have hcop : p.Coprime (n+1) := hp.out.coprime_iff_not_dvd.mpr fun h' =>
        hp.out.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h')
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, vp_nat_cop hcop, add_zero, he, Nat.cast_mul, Nat.cast_pow, hmul]
  have hh := h.deriv hx
  rw [h.deriv_fact hx] at hh
  have hnot := hh.trans_ne (mul_ne_zero (mul_ne_zero hn0 hnp) hm)
  have hno := right_ne_zero_of_mul hnot
  have hno' := right_ne_zero_of_mul hno
  refine ⟨left_ne_zero_of_mul hno', ?_⟩
  have he := congrArg vp hh
  rw [vp_mul (left_ne_zero_of_mul hnot) hno, vp_mul (pow_ne_zero _ hm) hno',
    vp_mul (left_ne_zero_of_mul hno') (right_ne_zero_of_mul hno'),
    vp_mul (mul_ne_zero hn0 hnp) hm, hpv, vp_pow, vp_eq_zero hx0, vp_eq_zero hx1] at he
  simpa using he

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {p n r m : ℕ} [hp : Fact p.Prime] {A B : Finset (PadicAlgCl p)}
  {x y ζ : PadicAlgCl p}

lemma vp_pos (h : x ≠ 0) : 0 < vp x ↔ ‖x‖ < 1 := by
  rw [vp, div_pos_iff_of_pos_right (logP p), neg_pos]
  nth_rw 1 [← Real.log_one]
  exact Real.log_lt_log_iff (norm_pos_iff.mpr h) one_pos

lemma vp_distinct (hx : x ≠ ζ) (hy : y ≠ ζ) (h : vp (x-ζ) ≠ vp (y-ζ)) :
    vp (x-y) = min (vp (x-ζ)) (vp (y-ζ)) := by
  rcases lt_trichotomy ‖x-ζ‖ ‖y-ζ‖ with h1 | h1 | h1
  · rw [min_eq_right (vp_lt (sub_ne_zero.mpr hx) h1).le]
    have he : ‖x-y‖ = ‖y-ζ‖ :=
      (norm_sub_rev _ _).trans ((congrArg (fun t => ‖t‖) (sub_sub_sub_cancel_right y x ζ).symm).trans
        (norm_sub_eq h1))
    simp [vp,he]
  · exact False.elim (h (by simp [vp,h1]))
  · rw [min_eq_left (vp_lt (sub_ne_zero.mpr hy) h1).le]
    have he : ‖x-y‖ = ‖x-ζ‖ :=
      (congrArg (fun t => ‖t‖) (sub_sub_sub_cancel_right x y ζ).symm).trans (norm_sub_eq h1)
    simp [vp,he]

lemma SplitAt.stack (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    Stack (fun x => vp (x-ζ)) p (loss ζ) r (patch A (fun x => vp (x-ζ)))
      (patch B (fun x => vp (x-ζ))) :=
  (h.spec s hz).stack h.disj (h.cuts s hz) (h.swap.cuts s hz)

lemma SplitAt.small_shell (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1)
    (h0 : loss ζ = 0) (hx : x ∈ A) : 2 * vp (x-ζ) ≤ 1 := by
  have hs := h.spec s hz
  have hx' := mem_union_left B hx
  rcases (hs.nonneg x hx').eq_or_lt with e|ht
  · change 0 = vp (x-ζ) at e; rw [← e]; norm_num
  obtain ⟨k,_,he⟩ := hs.capture hx' ht
  have h2 : 2 ≤ width p (loss ζ) k := by
    apply le_trans _ (width_mono s.prime.two_le _ (Nat.zero_le k))
    rw [h0, width_zero, Nat.sub_zero]; exact s.prime.two_le
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h2 : (2:ℝ) ≤ width p (loss ζ) k)
    ht.le).trans_eq he

lemma SplitAt.double_cut (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1)
    (h0 : loss ζ = 0) : clipped A ζ 2 = 2 * clipped A ζ 1 := by
  rw [clipped, clipped, mul_sum]
  apply sum_congr rfl
  intro x hx
  have ht := h.small_shell s hz h0 hx
  rw [min_eq_right ht, one_mul, min_eq_right (by linarith)]

lemma SplitAt.first_cut (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1)
    (h0 : loss ζ = 0) : clipped A ζ 1 + clipped B ζ 1 = r := by
  have he := (h.spec s hz).eq 1 one_pos
  rw [transform, sum_union h.disj, transform, h0] at he
  change clipped A ζ 1 + clipped B ζ 1 = _
  rw [clipped, clipped, he]
  have hsz : ∀ i : ℕ, (1:ℝ) ≤ width p 0 i := by
    intro i
    have hw := width_mono s.prime.two_le 0 (Nat.zero_le i)
    rw [width_zero, Nat.sub_zero] at hw
    exact_mod_cast s.prime.pos.trans_le hw
  simp only [min_eq_right (hsz _), sum_const, nsmul_eq_mul, mul_one, card_range]

lemma SplitAt.exceptional (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1)
    (hp2 : p = 2) (h0 : loss ζ = 0) (hx : x ∈ A) (hv : 2*vp (x-ζ) = 1) :
    vp (eval x (linProd B)) ≤ clipped B ζ 1 := by
  have h1 : ζ ≠ 1 := by intro he; rw [loss_eq he] at h0; omega
  have hn := h.not_center s hz
  have hne : x-ζ ≠ 0 := sub_ne_zero.mpr (by intro he; rw [he] at hx; contradiction)
  have hl : ‖ζ-x‖ < 1 := by
    rw [norm_sub_rev]; exact (vp_pos hne).mp (by linarith)
  have hζ := norm_unity s.hm.ne' hz
  have hζ' := unity_separation s.hm s.cop hz h1
  have hu : ‖x‖ = 1 := by
    have he := norm_sub_eq (show ‖ζ-x‖ < ‖ζ‖ by rwa [hζ])
    rwa [sub_sub_cancel,hζ] at he
  have hu' : ‖x-1‖ = 1 := by
    have he := norm_sub_eq (show ‖ζ-x‖ < ‖ζ-1‖ by rw [norm_sub_rev ζ 1, hζ']; exact hl)
    rwa [sub_sub_sub_cancel_left,norm_sub_rev ζ 1,hζ'] at he
  obtain ⟨hg,he⟩ := h.deriv_unit s hx hu hu'
  have ht : eval (x-ζ) (derivative (taylor ζ (linProd A))) = eval x (derivative (linProd A)) := by
    rw [← taylor_derivative, taylor_apply, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
  obtain ⟨a,ha⟩ := h.cuts s hz 1
  change clipped A ζ (↑(1:ℕ)) = (a:ℝ) at ha
  rw [Nat.cast_one] at ha
  have hgv : gv 2 (taylor ζ (linProd A)) = 2*(a:ℝ) := by
    rw [gv_prod (by norm_num) A hn, h.double_cut s hz h0, ha]
  obtain ⟨G,hG⟩ := h.apoly
  have hc : ∀ i : ℕ, (taylor ζ (linProd A)).coeff i ≠ 0 →
      ∃ k : ℕ, vp ((taylor ζ (linProd A)).coeff i) = k := by
    intro i hi
    have hm := translated_coeff G ζ i
    erw [hG] at hm
    exact vp_adjoin s.hm s.cop hz hm hi
  have hd := deriv_even hp2 hgv hc hne hv (ht.trans_ne hg)
  rw [ht,← ha] at hd
  linarith [h.first_cut s hz h0]

lemma SplitAt.bound_row (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1)
    (hx : x ∈ patch A (fun x => vp (x-ζ))) :
    ∑ y ∈ B, vp (x-y) ≤ ∑ y ∈ B, min (vp (x-ζ)) (vp (y-ζ)) := by
  have hx' := patch_mem.mp hx
  by_cases hc : ∃ y ∈ patch B (fun x => vp (x-ζ)), vp (x-ζ) = vp (y-ζ)
  · obtain ⟨y,hy,he⟩ := hc
    obtain ⟨hp2,h0,hv⟩ := (h.stack s hz).collision s.prime.two_le hx hy he
    have hu := h.exceptional s hz hp2 h0 hx'.1 hv
    have hxy : ∀ y ∈ B, x-y ≠ 0 := fun y hy => sub_ne_zero.mpr
      (by rintro rfl; exact disjoint_left.mp h.disj hx'.1 hy)
    rw [linProd_eval, vp_prod B _ hxy] at hu
    apply hu.trans
    apply sum_le_sum
    intro y hy
    have ht := h.swap.small_shell s hz h0 hy
    change 2 * vp (x-ζ) = 1 at hv
    rw [one_mul, min_eq_right (by linarith : vp (y-ζ) ≤ vp (x-ζ))]
    exact min_le_right _ _
  apply sum_le_sum
  intro y hy
  have hne : vp (x-ζ) ≠ vp (y-ζ) := by
    intro he
    exact hc ⟨y, patch_mem.mpr ⟨hy, hx'.2.trans_eq he⟩, he⟩
  exact (vp_distinct (by intro e; subst x; exact h.not_center s hz hx'.1)
    (by intro e; subst y; exact h.swap.not_center s hz hy) hne).le

lemma SplitAt.bound_patch (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    ∑ x ∈ patch A (fun x => vp (x-ζ)), ∑ y ∈ B, vp (x-y) ≤ cap p (loss ζ) r := by
  apply (sum_le_sum fun _ hx => h.bound_row s hz hx).trans
  apply le_trans _ ((h.stack s hz).bound s.prime.two_le (loss_le ζ)).full
  apply sum_le_sum
  intro x hx
  apply le_of_eq; symm
  apply sum_subset (patch_sub _ _)
  intro y hy hn
  have hle := (h.spec s hz).nonneg y (mem_union_right A hy)
  have he := hle.eq_of_not_lt (fun hp => hn (patch_mem.mpr ⟨hy,hp⟩))
  exact (min_eq_right (he.ge.trans (patch_mem.mp hx).2.le)).trans he.symm

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {p n r m : ℕ} [hp : Fact p.Prime] {A B : Finset (PadicAlgCl p)}
  {x y ζ η : PadicAlgCl p}

def centers (p m : ℕ) [Fact p.Prime] := nthRootsFinset m (1:PadicAlgCl p)
def near (A : Finset (PadicAlgCl p)) (ζ : PadicAlgCl p) := patch A fun x => vp (x-ζ)
def cohort (A : Finset (PadicAlgCl p)) (m : ℕ) := (centers p m).biUnion (near A)

lemma center_mem (hm : 0 < m) : ζ ∈ centers p m ↔ ζ^m = 1 := mem_nthRootsFinset hm _

lemma center_card (p : ℕ) [Fact p.Prime] (hm : 0 < m) : (centers p m).card = m := by
  have hm0 : (m:PadicAlgCl p) ≠ 0 := by exact_mod_cast hm.ne'
  have hs := separable_X_pow_sub_C (1:PadicAlgCl p) hm0 one_ne_zero
  rw [centers, nthRootsFinset_def, nthRoots, Multiset.toFinset_card_of_nodup (nodup_roots hs)]
  change ((X^m - C (1:PadicAlgCl p)).roots.card) = _
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots.symm, natDegree_X_pow_sub_C]

lemma unity_distance (hm : 0 < m) (hc : p.Coprime m) (hz : ζ^m = 1) (he : η^m = 1)
    (hne : ζ ≠ η) : ‖ζ-η‖ = 1 := by
  have h0 : ζ ≠ 0 := norm_ne_zero_iff.mp ((norm_unity hm.ne' hz).trans_ne one_ne_zero)
  have hh := unity_separation hm hc
    (show (η/ζ)^m = 1 by rw [div_pow,he,hz,div_one])
    (fun h => hne ((div_eq_one_iff_eq h0).mp h).symm)
  rw [← div_self h0, ← sub_div, norm_div, norm_unity hm.ne' hz, div_one] at hh
  exact hh

lemma near_mem (h : x ∈ near A ζ) : x ∈ A ∧ ‖x-ζ‖ < 1 := by
  obtain ⟨ha,hv⟩ := patch_mem.mp h
  refine ⟨ha,?_⟩
  by_cases he : x-ζ = 0
  · simp [he]
  exact (vp_pos he).mp hv

lemma near_unit (hm : 0 < m) (hz : ζ^m = 1) (h : x ∈ near A ζ) : ‖x‖ = 1 := by
  have he := norm_unity hm.ne' hz
  have hh := norm_sub_eq (show ‖ζ-x‖ < ‖ζ‖ from
    (norm_sub_rev ζ x).trans_lt ((near_mem h).2.trans_eq he.symm))
  rwa [sub_sub_cancel, he] at hh

lemma near_disjoint (A : Finset (PadicAlgCl p)) (hm : 0 < m) (hc : p.Coprime m) :
    (↑(centers p m) : Set (PadicAlgCl p)).PairwiseDisjoint (near A) := by
  intro ζ hz η he hn
  apply disjoint_left.mpr
  intro x hx hy
  have h1 := (near_mem hx).2
  have h2 := (near_mem hy).2
  have hlt := (norm_sub (x-η) (x-ζ)).trans_lt (max_lt h2 h1)
  rw [sub_sub_sub_cancel_left, unity_distance hm hc ((center_mem hm).mp hz)
    ((center_mem hm).mp he) hn] at hlt
  exact lt_irrefl _ hlt

lemma cohort_sub (A : Finset (PadicAlgCl p)) (m : ℕ) : cohort A m ⊆ A :=
  biUnion_subset.mpr fun _ _ => patch_sub _ _

lemma cohort_unit (hm : 0 < m) (h : x ∈ cohort A m) : ‖x‖ = 1 := by
  obtain ⟨ζ,hz,hx⟩ := mem_biUnion.mp h
  exact near_unit hm ((center_mem hm).mp hz) hx

lemma center_loss (p : ℕ) [Fact p.Prime] (hm : 0 < m) :
    ∑ ζ ∈ centers p m, loss ζ = 2 := by
  have h1 : (1:PadicAlgCl p) ∈ centers p m := (center_mem hm).mpr (one_pow _)
  rw [sum_eq_single_of_mem _ h1 (fun _ _ h => loss_ne h), loss_eq rfl]

lemma SplitAt.cohort_size (h : SplitAt n A B) (s : Shape p n r m) :
    (cohort A m).card + (cohort B m).card + 2 = p^r*m := by
  have he : ∑ ζ ∈ centers p m, ((near A ζ).card + (near B ζ).card + loss ζ) =
      ∑ _ζ ∈ centers p m, p^r := by
    apply sum_congr rfl
    intro ζ hz
    have hb := ((h.stack s ((center_mem s.hm).mp hz)).bound s.prime.two_le (loss_le ζ)).size
    rw [base, ite_eq_right s.hr.ne'] at hb
    exact hb
  rw [sum_add_distrib, sum_add_distrib, center_loss _ s.hm,
    ← card_biUnion (near_disjoint A s.hm s.cop), ← card_biUnion (near_disjoint B s.hm s.cop),
    sum_const, center_card _ s.hm, smul_eq_mul, mul_comm m] at he
  exact he

lemma normprod_eval_zero (A : Finset (PadicAlgCl p)) :
    ‖eval 0 (linProd A)‖ = ∏ x ∈ A, ‖x‖ := by
  simp [linProd_eval, norm_prod]

lemma SplitAt.prod_const (h : SplitAt n A B) :
    ‖(n:PadicAlgCl p)‖ = (∏ x ∈ A, ‖x‖)*(∏ y ∈ B, ‖y‖) := by
  have he := congrArg (eval (0:PadicAlgCl p)) h.fact
  rw [tri_eval, zero_pow (by omega : n+1 ≠ 0), mul_zero, sub_zero, zero_add,
    eval_mul, eval_pow, eval_sub, eval_X, eval_C, zero_sub, neg_sq, one_pow, one_mul, eval_mul] at he
  rw [he, norm_mul, normprod_eval_zero, normprod_eval_zero]

lemma SplitAt.leftover (h : SplitAt n A B) (s : Shape p n r m)
    (hsize : A.card+B.card+1 = n) (hx : x ∈ A) (hout : x ∉ cohort A m) :
    ‖x‖ < 1 ∧ cohort B m = B := by
  have hlt : (cohort A m).card < A.card :=
    card_lt_card ⟨cohort_sub A m, fun hh => hout (hh hx)⟩
  have hle := card_le_card (cohort_sub B m)
  have he := h.cohort_size s
  have hn : n = p^r*m := s.eq.resolve_left (by omega)
  have hb : cohort B m = B := eq_of_subset_of_card_le (cohort_sub B m) (by omega)
  have ha : insert x (cohort A m) = A := by
    apply eq_of_subset_of_card_le (insert_subset hx (cohort_sub A m))
    rw [card_insert_of_notMem hout]; omega
  refine ⟨?_,hb⟩
  have hnorm : ‖(n:PadicAlgCl p)‖ < 1 :=
    (nat_norm_lt_one n).mpr (by rw [hn]; exact dvd_mul_of_dvd_left (dvd_pow_self _ s.hr.ne') _)
  rw [h.prod_const, ← ha, ← hb, prod_insert hout,
    prod_eq_one (s := cohort A m) (fun _ hy => cohort_unit s.hm hy),
    prod_eq_one (s := cohort B m) (fun _ hy => cohort_unit s.hm hy), mul_one, mul_one] at hnorm
  exact hnorm

lemma SplitAt.sum_classes {M : Type*} [AddCommMonoid M] (h : SplitAt n A B)
    (s : Shape p n r m) (hsize : A.card+B.card+1 = n) (f : PadicAlgCl p → M)
    (hf : ∀ x ∈ A, ‖x‖ < 1 → cohort B m = B → f x = 0) :
    ∑ x ∈ A, f x = ∑ ζ ∈ centers p m, ∑ x ∈ near A ζ, f x := by
  rw [← sum_biUnion (near_disjoint A s.hm s.cop)]
  symm
  apply sum_subset (cohort_sub A m)
  intro x hx hout
  obtain ⟨h1,h2⟩ := h.leftover s hsize hx hout
  exact hf x hx h1 h2

lemma SplitAt.bound_all (h : SplitAt n A B) (s : Shape p n r m)
    (hsize : A.card+B.card+1 = n) :
    ∑ x ∈ A, ∑ y ∈ B, vp (x-y) ≤ ∑ ζ ∈ centers p m, (cap p (loss ζ) r : ℝ) := by
  rw [h.sum_classes s hsize (fun x => ∑ y ∈ B, vp (x-y)) ?_]
  · exact sum_le_sum fun _ hz => h.bound_patch s ((center_mem s.hm).mp hz)
  intro x _ hx hb
  apply sum_eq_zero
  intro y hy
  have ht := cohort_unit s.hm (show y ∈ cohort B m by rwa [hb])
  exact vp_eq_zero ((norm_sub_rev _ _).trans ((norm_sub_eq (hx.trans_eq ht.symm)).trans ht))

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {p n r m : ℕ} [hp : Fact p.Prime] {A B : Finset (PadicAlgCl p)}
  {x y ζ : PadicAlgCl p}

def moment {K : Type*} [Field K] (x : K) := x - x⁻¹

lemma sum_small {ι : Type*} (A : Finset ι) (f : ι → PadicAlgCl p)
    (h : ∀ x ∈ A, ‖f x‖ < 1) : ‖∑ x ∈ A, f x‖ < 1 := by
  rcases A.eq_empty_or_nonempty with h0|h0
  · simp [h0]
  obtain ⟨x,hx,he⟩ := (PadicAlgCl.isNonarchimedean p).finset_image_add_of_nonempty f h0
  exact he.trans_lt (h x hx)

lemma moment_norm_le (hx : ‖x‖ = 1) : ‖moment x‖ ≤ 1 :=
  (norm_sub _ _).trans (max_le hx.le (by rw [norm_inv, hx, inv_one]))

lemma moment_close (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x-y‖ < 1) :
    ‖moment x - moment y‖ < 1 := by
  have h0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have h1 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have he : x⁻¹ - y⁻¹ = (y-x)/(x*y) := by field_simp
  rw [moment, moment, sub_sub_sub_comm, he]
  apply (norm_sub _ _).trans_lt
  rw [norm_div, norm_mul, hx, hy, norm_sub_rev y x, mul_one, div_one, max_self]
  exact h

lemma SplitAt.near_small (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    ‖∑ x ∈ near A ζ, moment x‖ < 1 := by
  have h0 : ‖∑ x ∈ near A ζ, (moment x - moment ζ)‖ < 1 := by
    apply sum_small
    intro x hx
    exact moment_close (near_unit s.hm hz hx) (norm_unity s.hm.ne' hz) (near_mem hx).2
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h0
  have h1 : ‖((near A ζ).card:PadicAlgCl p) * moment ζ‖ < 1 := by
    by_cases hn : ζ = 1
    · simp [hn,moment]
    have hd : p ∣ (near A ζ).card := (h.stack s hz).dvd_size s.prime.two_le (loss_ne hn)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (moment_norm_le (norm_unity s.hm.ne' hz))).trans_lt
      ((nat_norm_lt_one _).mpr hd)
  have hh := (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt h0 h1)
  rwa [sub_add_cancel] at hh

lemma SplitAt.moment_small (h : SplitAt n A B) (s : Shape p n r m)
    (hsize : A.card + B.card + 1 = n) (hu : ∀ x ∈ A, ‖x‖ = 1) :
    ‖∑ x ∈ A, moment x‖ < 1 := by
  rw [h.sum_classes s hsize moment (fun x hx he _ => False.elim (he.ne (hu x hx)))]
  exact sum_small _ _ fun _ hz => h.near_small s ((center_mem s.hm).mp hz)

lemma SplitAt.all_units (h : SplitAt n A B) (hn : 0 < n) (hunit : ‖eval 0 (linProd A)‖ = 1) :
    ∀ x ∈ A, ‖x‖ = 1 := by
  intro x hx
  rw [normprod_eval_zero, ← mul_prod_erase _ _ hx] at hunit
  apply le_antisymm (h.norm_le hn hx)
  have hi : ∏ y ∈ A.erase x, ‖y‖ ≤ 1 :=
    prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ hy => h.norm_le hn (mem_of_mem_erase hy))
  exact hunit.ge.trans (mul_le_of_le_one_right (norm_nonneg _) hi)

lemma int_norm_lt_one (a : ℤ) :
    ‖(a : PadicAlgCl p)‖ < 1 ↔ p ∣ a.natAbs := by
  rw [← nat_norm_lt_one (p := p)]
  cases a with
  | ofNat k => simp
  | negSucc k =>
    simp
    rw [← neg_add,norm_neg,add_comm (1 : PadicAlgCl p)]

lemma SplitAt.moment_dvd (h : SplitAt n A B) (s : Shape p n r m)
    (hsize : A.card + B.card + 1 = n) {a J : ℤ} (ha : eval 0 (linProd A) = a)
    (hj : (J : PadicAlgCl p) = a * ∑ x ∈ A, moment x) (hpa : ¬p ∣ a.natAbs) :
    p ∣ J.natAbs := by
  have hu : ‖(a:PadicAlgCl p)‖ = 1 :=
    (IsUltrametricDist.norm_intCast_le_one _ _).eq_of_not_lt (mt (int_norm_lt_one _).mp hpa)
  have hn : 0 < n := by omega
  apply (int_norm_lt_one _).mp
  rw [hj, norm_mul, hu, one_mul]
  exact h.moment_small s hsize (h.all_units hn (by rw [ha,hu]))

end ShortSeries
end
