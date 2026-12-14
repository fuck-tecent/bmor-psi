import Mathlib
open Finset
namespace AquilaMask

private theorem range_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ u ∈ range q, f (u : ZMod q) = ∑ z : ZMod q, f z := by
  apply sum_bij (s := range q) (t := (univ : Finset (ZMod q))) (fun u _ => (u : ZMod q))
  · simp
  · intro u hu v hv eq
    have := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hu),
      Nat.mod_eq_of_lt (mem_range.mp hv)] using this
  · intro z _
    exact ⟨z.val, mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro u _; rfl

private noncomputable def phase (e : ℕ) (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((e:ℝ)*α:ℝ):ℂ))

private theorem complete (q m N e : ℕ) (hq : 0 < q) :
    (∑ j ∈ range q, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
       (j : ℂ) * (((m*e : ℕ) : ℂ) - (N : ℂ)) / (q : ℂ))) =
        (if (m*e) % q = N % q then (q : ℂ) else 0) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  have hx (j : ℕ) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (((m*e : ℕ) : ℂ) - (N : ℂ)) / (q : ℂ)) =
        ZMod.stdAddChar ((j : ZMod q) * (((m*e:ℕ) : ZMod q) - (N : ZMod q))) := by
    have hh := ZMod.stdAddChar_coe (N := q) ((j : ℤ) * (((m*e : ℕ):ℤ) - (N : ℤ)))
    push_cast at hh ⊢
    rw [hh]
    congr 1
    ring
  simp_rw [hx]
  rw [range_zmod (fun j => ZMod.stdAddChar (j * (((m*e:ℕ):ZMod q)-(N : ZMod q))))]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  have eq : ((m*e:ℕ) : ZMod q) - (N : ZMod q) = 0 ↔ (m*e) % q = N % q := by
    rw [sub_eq_zero]
    constructor
    · intro t; simpa only [ZMod.val_natCast] using congrArg ZMod.val t
    · intro t; exact ZMod.val_injective q (by simpa only [ZMod.val_natCast] using t)
  simp only [eq]
  split_ifs <;> simp

private noncomputable def coeff (N j q : ℕ) : ℂ :=
  Complex.exp (- (2 * Real.pi * Complex.I * (j : ℂ) * (N : ℂ) / (q : ℂ)))

private lemma coeff_norm (N j q : ℕ) : ‖coeff N j q‖ = 1 := by
  unfold coeff
  rw [Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

private lemma factor (j e m N q : ℕ) (α : ℝ) :
  phase e α * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) *
        (((m*e:ℕ):ℂ) - (N:ℂ)) / (q:ℂ)) =
        coeff N j q * phase e (α + j * m / q) := by
  unfold phase coeff
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem mask (s : Finset ℕ) (f : ℕ → ℂ) (q m N : ℕ) (hq : 0 < q) (B : ℝ)
    (h : ∀ α : ℝ, ‖∑ e ∈ s, f e * phase e α‖ ≤ B) (α : ℝ) :
    ‖∑ e ∈ s.filter (fun e => (m*e) % q=N % q), f e * phase e α‖ ≤ B := by
  classical
  let P := fun e : ℕ => (m*e) % q=N % q
  have hid : (q:ℂ) * (∑ e ∈ s.filter P, f e * phase e α) =
      ∑ j ∈ range q, coeff N j q * (∑ e ∈ s, f e * phase e (α+j*m/q)) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    calc
      (q:ℂ) * (if P e then f e * phase e α else 0) =
          f e * phase e α * (if (m*e) % q=N % q then (q:ℂ) else 0) := by
             by_cases hp : (m*e) % q=N % q <;> simp [P, hp, mul_comm]
      _ = _ := by
        rw [← complete q m N e hq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [mul_assoc, factor]
        ring
  have ha : ‖(q:ℂ) * (∑ e ∈ s.filter P, f e * phase e α)‖ ≤ (q : ℝ) * B := calc
    _ = _ := congrArg norm hid
    _ ≤ ∑ j ∈ range q, ‖coeff N j q * (∑ e ∈ s, f e * phase e (α+j*m/q))‖ := norm_sum_le ..
    _ ≤ ∑ _j ∈ range q, B := by
      apply Finset.sum_le_sum
      intro j hj
      simpa [norm_mul, coeff_norm] using h (α+j*m/q)
    _ = _ := by simp
  rw [norm_mul, Complex.norm_natCast] at ha
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hq : (0:ℝ)<q)).mp ha

theorem pairMaskBound (s : Finset ℕ) (f : ℕ → ℂ) (k l : ℕ) (hk : 0<k) (hl : 0<l) (N m : ℕ) (B : ℝ)
    (h : ∀ α : ℝ, ‖∑ e ∈ s, f e * Complex.exp (2 * Real.pi * Complex.I * (((e:ℝ)*α:ℝ):ℂ))‖ ≤ B) :
    ‖∑ e ∈ s.filter (fun e => (m*e) % k=N % k ∧ l∣e), f e‖ ≤ B := by
  classical
  let s₁ := s.filter (fun e => (m*e) % k=N % k)
  have h₁ (α : ℝ) : ‖∑ e ∈ s₁, f e * phase e α‖ ≤ B := mask s f k m N hk B h α
  have h₂ := mask s₁ f l 1 0 hl B h₁ 0
  simpa [s₁, phase, Finset.filter_filter, Nat.dvd_iff_mod_eq_zero] using h₂

end AquilaMask



namespace DotAquilaAbel
open Finset

private theorem summation (g : ℕ → ℂ) (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Icc a b, w j • g j = w b • (∑ j ∈ Icc a b, g j) +
      ∑ j ∈ Ico a b, (w j - w (j+1)) • (∑ i ∈ Icc a j, g i) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Icc_succ_top (by omega : a ≤ b+1), sum_Icc_succ_top (by omega : a ≤ b+1),
      sum_Ico_succ_top hab, ih, smul_add, sub_smul]
    abel

private theorem tel (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Ico a b, (w j - w (j+1)) = w a - w b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [sum_Ico_succ_top hab, ih]; ring

theorem abel_Icc (g : ℕ → ℂ) (w : ℕ → ℝ) (a b : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ j, 0 ≤ w j)
    (hdec : ∀ j ∈ Ico a b, w (j+1) ≤ w j)
    (hG : ∀ j ∈ Icc a b, ‖∑ i ∈ Icc a j, g i‖ ≤ M) :
    ‖∑ j ∈ Icc a b, w j • g j‖ ≤ M * w a := by
  by_cases hab : a ≤ b
  · have hb := hG b (mem_Icc.mpr ⟨hab,le_rfl⟩)
    rw [summation g w hab]
    calc
      _ ≤ ‖w b • ∑ j ∈ Icc a b, g j‖ +
        ‖∑ j ∈ Ico a b, (w j - w (j+1)) • (∑ i ∈ Icc a j, g i)‖ := norm_add_le _ _
      _ ≤ (w b)*M + ∑ j ∈ Ico a b, (w j - w (j+1))*M := by
        apply add_le_add
        · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw b)]
          exact mul_le_mul_of_nonneg_left hb (hw b)
        · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
          intro j hj
          have hj' := mem_Ico.mp hj
          have hpos := sub_nonneg.mpr (hdec j hj)
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hpos]
          exact mul_le_mul_of_nonneg_left (hG j (mem_Icc.mpr ⟨hj'.1,hj'.2.le⟩)) hpos
      _ = _ := by rw [← sum_mul, tel w hab]; ring
  · rw [Icc_eq_empty_of_lt (by omega : b < a),sum_empty,norm_zero]
    exact mul_nonneg hM (hw a)

private theorem logNat_mono : Monotone (fun j : ℕ => Real.log (j : ℝ)) := by
  intro j k hjk
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using Real.log_natCast_nonneg k
  · exact Real.log_le_log (by exact_mod_cast hj) (by exact_mod_cast hjk)

theorem log_refl_abel (g : ℕ → ℂ) (a b N c k : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hG : ∀ j ∈ Icc a b, ‖∑ i ∈ Icc a j, g i‖ ≤ M) :
    ‖∑ e ∈ Icc a b, (Real.log (((N-c*e)/k : ℕ) : ℝ) : ℂ) * g e‖ ≤
      M * Real.log (N : ℝ) := by
  let w := fun e : ℕ => Real.log (((N-c*e)/k : ℕ) : ℝ)
  have hdec (e : ℕ) : w (e+1) ≤ w e := by
    apply logNat_mono
    exact Nat.div_le_div_right (Nat.sub_le_sub_left
      (Nat.mul_le_mul_left c (Nat.le_succ e)) N)
  have htop : w a ≤ Real.log (N : ℝ) :=
    logNat_mono ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have H := (abel_Icc g w a b M hM (fun _ => Real.log_natCast_nonneg _)
    (fun e _ => hdec e) hG).trans (mul_le_mul_of_nonneg_left htop hM)
  simpa only [w, Complex.real_smul] using H

/-- A predicate may include coprimality, congruence, a norm cutoff, or all three. -/
theorem log_refl_abel_filter (g : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P]
    (a b N c k : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hG : ∀ j ∈ Icc a b, ‖∑ i ∈ (Icc a j).filter P, g i‖ ≤ M) :
    ‖∑ e ∈ (Icc a b).filter P, (Real.log (((N-c*e)/k : ℕ) : ℝ) : ℂ) * g e‖ ≤
      M * Real.log (N : ℝ) := by
  have hG' : ∀ j ∈ Icc a b, ‖∑ i ∈ Icc a j, (if P i then g i else 0)‖ ≤ M := by
    intro j hj
    simpa only [sum_filter] using hG j hj
  simpa only [sum_filter, mul_ite, mul_zero] using
    log_refl_abel (fun i => if P i then g i else 0) a b N c k M hM hG'

theorem log_refl_abel_real (g : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    (a b N c k : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hG : ∀ j ∈ Icc a b, |∑ i ∈ (Icc a j).filter P, g i| ≤ M) :
    |∑ e ∈ (Icc a b).filter P, (Real.log (((N-c*e)/k : ℕ) : ℝ)) * g e| ≤
      M * Real.log (N : ℝ) := by
  have hG' : ∀ j ∈ Icc a b, ‖∑ i ∈ (Icc a j).filter P, (g i : ℂ)‖ ≤ M := by
    intro j hj
    simpa only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using hG j hj
  have h := log_refl_abel_filter (fun i => (g i : ℂ)) P a b N c k M hM hG'
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using h


end DotAquilaAbel

open Finset
open scoped BigOperators
namespace AquilaInner

def muC (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℤ)

theorem muGcd (e H : ℕ) (hH : H ≠ 0) :
    (if e.Coprime H then (1 : ℂ) else 0) =
    ∑ l ∈ H.divisors, if l ∣ e then muC l else 0 := by
  classical
  have heq : H.divisors.filter (fun l => l ∣ e) = (e.gcd H).divisors := by
    ext l
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hl,_⟩,he⟩; exact ⟨⟨he,hl⟩, (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hH)).ne'⟩
    · rintro ⟨⟨he,hl⟩,_⟩; exact ⟨⟨hl,hH⟩,he⟩
  rw [← Finset.sum_filter, heq]
  have hh := congrArg (fun f : ArithmeticFunction ℤ => f (e.gcd H)) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hh
  have hc : (∑ l ∈ (e.gcd H).divisors, muC l) = ((∑ l ∈ (e.gcd H).divisors, ArithmeticFunction.moebius l : ℤ) : ℂ) := by simp [muC]
  rw [hc,hh]; by_cases h : e.Coprime H <;> simp_all [Nat.Coprime]

theorem norm_muC (l : ℕ) : ‖muC l‖ ≤ 1 := by
  rw [muC, Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := l))

theorem coprime_mask_bound {s : Finset ℕ} {H k m N : ℕ} (hH : H ≠ 0) (f : ℕ → ℂ) (B : ℝ)
    (hb : ∀ l ∈ H.divisors, ‖∑ e ∈ s.filter (fun e => m*e % k = N % k ∧ l∣e), f e‖ ≤ B) :
    ‖∑ e ∈ s.filter (fun e => m*e % k = N % k ∧ e.Coprime H), f e‖ ≤ H.divisors.card * B := by
  classical
  have heq : (∑ e ∈ s.filter (fun e => m*e % k = N % k ∧ e.Coprime H), f e) =
      ∑ l ∈ H.divisors, muC l * (∑ e ∈ s.filter (fun e => m*e % k = N % k ∧ l∣e), f e) := by
    simp only [Finset.mul_sum,Finset.sum_filter, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e he
    by_cases hx : m*e % k = N % k
    · simp only [hx,true_and]
      have hstep (l : ℕ) : (if l ∣ e then muC l * f e else 0) = (if l ∣ e then muC l else 0) * f e := by split_ifs <;> simp_all
      simp_rw [hstep]; rw [← Finset.sum_mul, ← muGcd e H hH]; split_ifs <;> simp
    · simp [hx]
  rw [heq]
  calc _ ≤ ∑ l ∈ H.divisors, ‖muC l * (∑ e ∈ s.filter (fun e => m*e % k = N % k ∧ l∣e), f e)‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ H.divisors, B := Finset.sum_le_sum (fun l hl => by rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (norm_muC l) (norm_nonneg _)).trans (by simpa using hb l hl))
    _ = _ := by simp
end AquilaInner


namespace AquilaInner
open Finset
noncomputable def shortR (Z n : ℕ) : ℝ := ∑ k ∈ n.divisors.filter (fun k => k ≤ Z), (ArithmeticFunction.moebius k : ℝ) * Real.log ((n/k:ℕ):ℝ)

theorem short_to_Icc (Z N m e : ℕ) (h : m*e < N) :
    shortR Z (N-m*e) = ∑ k ∈ Icc 1 Z, if m*e % k = N % k then (ArithmeticFunction.moebius k : ℝ) * Real.log (((N-m*e)/k:ℕ):ℝ) else 0 := by
  classical
  have hn : N-m*e ≠ 0 := by omega
  have eqs : ((N-m*e).divisors.filter (fun k => k ≤ Z)) = ((Icc 1 Z).filter (fun k => m*e % k = N % k)) := by
    ext k; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    change ((k ∣ N-m*e ∧ _) ∧ _) ↔ _ ∧ m*e ≡ N [MOD k]
    rw [Nat.modEq_iff_dvd' h.le]
    constructor
    · rintro ⟨⟨hd,_⟩,hk⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn),hk⟩,hd⟩
    · rintro ⟨⟨_,hk⟩,hd⟩; exact ⟨⟨hd,hn⟩,hk⟩
  simp only [shortR,eqs,Finset.sum_filter]

theorem remove_lower {A E : ℕ} (P : ℕ → Prop) [DecidablePred P] (hP : ∀ e f, e ≤ f → P e → P f)
    {S : Finset ℕ} (hS : S=(Icc A E).filter P) (hne : S.Nonempty) :
    ∃ a, A ≤ a ∧ a ≤ E ∧ S = Icc a E := by
  classical
  let a := S.min' hne
  have ha : a ∈ S := S.min'_mem hne
  have hpa := ha; rw [hS,mem_filter,mem_Icc] at hpa
  refine ⟨a,hpa.1.1,hpa.1.2,?_⟩
  ext e; constructor
  · intro he; have hpe := he; rw [hS,mem_filter,mem_Icc] at hpe
    exact mem_Icc.mpr ⟨S.min'_le e he,hpe.1.2⟩
  · intro he; obtain ⟨hae,heE⟩ := mem_Icc.mp he
    rw [hS,mem_filter,mem_Icc]; exact ⟨⟨hpa.1.1.trans hae,heE⟩,hP a e hae hpa.2⟩

end AquilaInner

namespace AquilaSwap
open Finset

theorem finite_expand_bound (S K : Finset ℕ) (f coeff : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop) [∀ k, DecidablePred (P k)] (B : ℝ)
    (hb : ∀ k ∈ K, |∑ e ∈ S.filter (P k), b k e| ≤ B)
    (hc : ∀ k ∈ K, |coeff k| ≤ 1)
    (hf : ∀ e ∈ S, f e = ∑ k ∈ K, if P k e then coeff k*b k e else 0) :
    |∑ e ∈ S, f e| ≤ K.card*B := by
  classical
  have heq : (∑ e ∈ S, f e) = ∑ k ∈ K, coeff k*(∑ e ∈ S.filter (P k), b k e) := by
    rw [Finset.sum_congr rfl hf, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k hk
    simp [Finset.sum_filter, Finset.mul_sum]
  rw [heq]
  calc _ ≤ ∑ k ∈ K, |coeff k * (∑ e ∈ S.filter (P k), b k e)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _k ∈ K, B := Finset.sum_le_sum fun k hk => by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hc k hk) (abs_nonneg _)).trans (by simpa using hb k hk)
    _ = _ := by simp
end AquilaSwap

namespace AquilaInner
open Finset

theorem row_core (N H m A E Z : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hH : H ≠ 0) (hA : 1 ≤ A) (hP : ∀ e f, e ≤ f → P e → P f) (hm : m*E < N)
    (B : ℝ) (hB : 0 ≤ B)
    (henv : ∀ a b : ℕ, 1 ≤ a → b ≤ E → ∀ α : ℝ, ‖∑ e ∈ Icc a b, muC e * Complex.exp (2 * Real.pi * Complex.I * (((e:ℝ)*α:ℝ):ℂ))‖ ≤ B) :
    |∑ e ∈ (Icc A E).filter (fun e => e.Coprime H ∧ P e), (ArithmeticFunction.moebius e : ℝ)*shortR Z (N-m*e)| ≤
    (Z:ℝ) * (H.divisors.card:ℝ) * B * Real.log N := by
  classical
  let S := (Icc A E).filter P
  have heq : (Icc A E).filter (fun e => e.Coprime H ∧ P e) = S.filter (fun e => e.Coprime H) := by
    ext e; simp [S,and_comm,and_assoc,and_left_comm]
  rw [heq]
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha,haE,hs⟩ := remove_lower P hP (show S=(Icc A E).filter P from rfl) hs
    rw [hs,Finset.sum_filter]
    let pred := fun k e : ℕ => m*e % k=N % k ∧ e.Coprime H
    let val := fun k e : ℕ => Real.log (((N-m*e)/k:ℕ):ℝ) * (ArithmeticFunction.moebius e:ℝ)
    have hw (k : ℕ) (hk : k ∈ Icc 1 Z) : |∑ e ∈ (Icc a E).filter (pred k), val k e| ≤ ((H.divisors.card:ℝ)*B) * Real.log N := by
      apply DotAquilaAbel.log_refl_abel_real _ (pred k) a E N m k _ (by positivity)
      intro j hj
      have hh (l : ℕ) (hl : l ∈ H.divisors) := AquilaMask.pairMaskBound (Icc a j) muC k l (mem_Icc.mp hk).1 (Nat.pos_of_mem_divisors hl) N m B (henv a j (hA.trans ha) (mem_Icc.mp hj).2)
      have hb := coprime_mask_bound (s:=Icc a j) (k:=k) (m:=m) (N:=N) hH muC B hh
      simpa only [pred,muC,← Complex.ofReal_intCast,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using hb
    have hpoint (e : ℕ) (he : e ∈ Icc a E) : (if e.Coprime H then (ArithmeticFunction.moebius e:ℝ)*shortR Z (N-m*e) else 0) =
        ∑ k ∈ Icc 1 Z, if pred k e then (ArithmeticFunction.moebius k:ℝ)*val k e else 0 := by
      have hme : m*e < N := lt_of_le_of_lt (Nat.mul_le_mul_left m (mem_Icc.mp he).2) hm
      by_cases hc : e.Coprime H
      · rw [ite_eq_left hc,short_to_Icc Z N m e hme,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k hk
        by_cases hq : m*e % k=N % k
        · rw [ite_eq_left hq, ite_eq_left (show pred k e from ⟨hq,hc⟩)]; dsimp [val]; ring
        · rw [ite_eq_right hq,ite_eq_right (show ¬pred k e from fun hp => hq hp.1)]; ring
      · simp [hc,pred]
    have hmu (k:ℕ) (_hk:k∈Icc 1 Z) : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=k))
    have hh := AquilaSwap.finite_expand_bound (Icc a E) (Icc 1 Z) _ (fun k => (ArithmeticFunction.moebius k:ℝ)) val pred _ hw hmu hpoint
    calc _ ≤ _ := hh
         _ = _ := by simp [Nat.card_Icc]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp; positivity
end AquilaInner



namespace DotAquilaEnvelope
open Finset

noncomputable def coeff (n : ℕ) (α : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius n : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))

private theorem coeff_norm (n : ℕ) (α : ℝ) : ‖coeff n α‖ = ‖((ArithmeticFunction.moebius n : ℝ) : ℂ)‖ := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * α : ℝ) : ℂ) =
      (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  simp only [coeff, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem uniformMuEnvelope
    (hRaw : ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧ ∀ x α : ℝ, x0 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, coeff n α‖ ≤ C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N E A b : ℕ, 4 ≤ N → 1 ≤ E → E ≤ N → b ≤ E → ∀ α : ℝ,
      ‖∑ n ∈ Icc A b, coeff n α‖ ≤ 2*K*(E : ℝ)^(3/4 : ℝ)*(1+Real.log N)^(3/4 : ℝ) := by
  obtain ⟨C,x0,hC,_,hRaw⟩ := hRaw
  let S : ℝ := ∑ n ∈ Icc 1 ⌈x0⌉₊, ‖((ArithmeticFunction.moebius n : ℝ) : ℂ)‖
  let K := max C S
  have hK : 0 < K := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro N E A b hN hE hEN hb α
  let W := (E : ℝ)^(3/4 : ℝ)*(1+Real.log N)^(3/4 : ℝ)
  have he1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hl1 : (1 : ℝ) ≤ 1 + Real.log N := by linarith [Real.log_natCast_nonneg N]
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow he1 (by norm_num)) (Real.one_le_rpow hl1 (by norm_num))
  have hpref (t : ℕ) (ht : t ≤ E) :
      ‖∑ n ∈ Icc 1 t, coeff n α‖ ≤ K * W := by
    by_cases htx : x0 ≤ (t : ℝ)
    · have hh := hRaw (t : ℝ) α htx
      rw [Nat.floor_natCast] at hh
      refine hh.trans ?_
      dsimp [W]
      rw [← mul_assoc]
      apply mul_le_mul
      · exact mul_le_mul (le_max_left C S)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ht) (by norm_num))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) hK.le
      · have hm : Real.log (t : ℝ) ≤ Real.log (N : ℝ) := by
          rcases Nat.eq_zero_or_pos t with rfl|htp
          · simpa using Real.log_natCast_nonneg N
          · exact Real.log_le_log (by exact_mod_cast htp) (by exact_mod_cast ht.trans hEN)
        exact Real.rpow_le_rpow (Real.log_natCast_nonneg _) (by linarith) (by norm_num)
      · exact Real.rpow_nonneg (Real.log_natCast_nonneg _) _
      · exact mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have htc : t ≤ ⌈x0⌉₊ := by
        exact_mod_cast (le_of_not_ge htx).trans (Nat.le_ceil x0)
      calc
        _ ≤ ∑ n ∈ Icc 1 t, ‖coeff n α‖ := norm_sum_le _ _
        _ = ∑ n ∈ Icc 1 t, ‖((ArithmeticFunction.moebius n : ℝ):ℂ)‖ :=
          sum_congr rfl fun n _ => coeff_norm n α
        _ ≤ S := sum_le_sum_of_subset_of_nonneg (fun i hi =>
          mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans htc⟩) (fun _ _ _ => norm_nonneg _)
        _ ≤ K := le_max_right _ _
        _ ≤ K*W := le_mul_of_one_le_right hK.le hW
  by_cases hAb : A ≤ b
  · have hsub : Icc 1 (A-1) ⊆ Icc 1 b := by
      intro n hn; simp only [mem_Icc] at hn ⊢; omega
    have hsets : Icc 1 b \ Icc 1 (A-1) = Icc (max 1 A) b := by
      ext n; simp only [mem_sdiff,mem_Icc,max_le_iff]; omega
    have hsum : ∑ n ∈ Icc A b, coeff n α = ∑ n ∈ Icc (max 1 A) b, coeff n α := by
      symm
      refine sum_subset ?_ ?_
      · intro n hn
        simp only [mem_Icc,max_le_iff] at hn ⊢; omega
      · intro n hn hnot
        simp only [mem_Icc,max_le_iff] at hn hnot
        have : n = 0 := by omega
        simp [this,coeff]
    rw [hsum, ← hsets, sum_sdiff_eq_sub hsub]
    calc
      _ ≤ ‖∑ n ∈ Icc 1 b, coeff n α‖ + ‖∑ n ∈ Icc 1 (A-1), coeff n α‖ := norm_sub_le _ _
      _ ≤ K*W + K*W := add_le_add (hpref _ hb) (hpref _ (by omega))
      _ = _ := by dsimp [W]; ring
  · rw [Icc_eq_empty_of_lt (by omega : b<A), sum_empty, norm_zero]
    positivity

end DotAquilaEnvelope


namespace GoldbachAquilaOuter

private theorem sum_inv_le {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    ∑ i ∈ S, (i:ℝ)⁻¹ ≤ 1 + Real.log N := by
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 N, (i:ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)
    _ ≤ _ := by simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log N

private theorem cutoff_le (N a r v d : ℕ) (ha : 1 ≤ a) (hr : 0 < r) (hv : 0 < v) (hd : 0 < d) :
    (((N-1)/(a*r*v*d):ℕ):ℝ) ≤ (N:ℝ)/(r:ℝ) * (v:ℝ)⁻¹ * (d:ℝ)⁻¹ := by
  let E := (N-1)/(a*r*v*d)
  have hden : r*v*d ≤ a*r*v*d := by simpa using Nat.mul_le_mul_right d (Nat.mul_le_mul_right v (Nat.mul_le_mul_right r ha))
  have hprod : E * (r*v*d) ≤ N := calc
    _ ≤ E * (a*r*v*d) := Nat.mul_le_mul_left E hden
    _ ≤ N - 1 := Nat.div_mul_le_self _ _
    _ ≤ N := Nat.sub_le _ _
  have hreal : (E:ℝ) * ((r:ℝ)*v*d) ≤ N := by exact_mod_cast hprod
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  calc (E:ℝ) ≤ (N:ℝ)/(r*v*d) := (le_div_iff₀ (by positivity)).mpr hreal
       _ = _ := by field_simp

theorem cutoff_sum_le {N a r : ℕ} (ha : 1 ≤ a) (hr : 0 < r)
    (V : Finset ℕ) (D : ℕ → Finset ℕ)
    (hV : V ⊆ Finset.Icc 1 N) (hD : ∀ v ∈ V, D v ⊆ Finset.Icc 1 N) :
    (∑ v ∈ V, ∑ d ∈ D v, (((N-1)/(a*r*v*d):ℕ):ℝ)) ≤
      (N:ℝ)/(r:ℝ) * (1 + Real.log N)^2 := by
  have hL : 0 ≤ 1 + Real.log (N:ℝ) := (by have := (sum_inv_le (N:=N) (S:=∅) (by simp)); simpa only [Finset.sum_empty] using this)
  calc
    _ ≤ ∑ v ∈ V, (N:ℝ)/r * (v:ℝ)⁻¹ * (1 + Real.log N) := by
      apply Finset.sum_le_sum
      intro v hv
      calc
        _ ≤ ∑ d ∈ D v, (N:ℝ)/r * (v:ℝ)⁻¹ * (d:ℝ)⁻¹ := by
          exact Finset.sum_le_sum (fun d hd => cutoff_le N a r v d ha hr (Finset.mem_Icc.mp (hV hv)).1 (Finset.mem_Icc.mp (hD v hv hd)).1)
        _ = (N:ℝ)/r * (v:ℝ)⁻¹ * ∑ d ∈ D v, (d:ℝ)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_le (hD v hv)) (by positivity)
    _ = (N:ℝ)/r * (∑ v ∈ V, (v:ℝ)⁻¹) * (1 + Real.log N) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (N:ℝ)/r * (1 + Real.log N) * (1 + Real.log N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_inv_le hV) (by positivity)) hL
    _ = _ := by ring

/-- Uniform inner row estimates sum to exactly the scale in the frozen target, without losing a logarithm. -/
theorem outer_budget {N a r : ℕ} {K : ℝ} (hN : 1 ≤ N) (ha : 1 ≤ a) (hr : 0 < r) (hK : 0 ≤ K)
    (V : Finset ℕ) (D : ℕ → Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hV : V ⊆ Finset.Icc 1 N) (hD : ∀ v ∈ V, D v ⊆ Finset.Icc 1 N)
    (hf : ∀ v ∈ V, ∀ d ∈ D v, |f v d| ≤ (((N-1)/(a*r*v*d):ℕ):ℝ) *
       K * (N:ℝ)^(-(1:ℝ)/2000) / (1 + Real.log N)^2) :
    |∑ v ∈ V, ∑ d ∈ D v, f v d| ≤ K * (N:ℝ)^((1999:ℝ)/2000) / r := by
  have hNR : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNR1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < 1 + Real.log (N:ℝ) := by linarith [Real.log_nonneg hNR1]
  let P : ℝ := K * (N:ℝ)^(-(1:ℝ)/2000) / (1+Real.log N)^2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  calc
    _ ≤ ∑ v ∈ V, |∑ d ∈ D v, f v d| := Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑ v ∈ V, ∑ d ∈ D v, |f v d| := Finset.sum_le_sum (fun v _ => Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ v ∈ V, ∑ d ∈ D v, (((N-1)/(a*r*v*d):ℕ):ℝ)*P := by
      refine Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun d hd => ?_))
      simpa [P, div_eq_mul_inv, mul_assoc] using hf v hv d hd
    _ = (∑ v ∈ V, ∑ d ∈ D v, (((N-1)/(a*r*v*d):ℕ):ℝ))*P := by simp only [Finset.sum_mul]
    _ ≤ ((N:ℝ)/r*(1+Real.log N)^2)*P := mul_le_mul_of_nonneg_right (cutoff_sum_le ha hr V D hV hD) hP
    _ = K*(N:ℝ)^((1999:ℝ)/2000)/r := by
      have hpow : (N:ℝ)^((1999:ℝ)/2000) = (N:ℝ) * (N:ℝ)^(-(1:ℝ)/2000) := by
        rw [show (1999:ℝ)/2000 = 1 + (-(1:ℝ)/2000) by norm_num, Real.rpow_add hNR, Real.rpow_one]
      rw [hpow]
      dsimp [P]
      field_simp [hL.ne']


/-- Put the precise filtered v- and d-domains of the frozen short-von-Mangoldt row in the harmonic box. -/
theorem frozen_index_bounds {N a h r V W U : ℕ} (hN : 4 ≤ N)
    (hv : Real.log (N:ℝ)^70 ≤ V) (hw : (W:ℝ) ≤ (N:ℝ)^((9:ℝ)/20)) :
    let vs := (Finset.Icc V W).filter (fun v => v.Coprime N)
    let ds := fun v => (Finset.Icc (U+1) ((N-1)/(a*r*v*(U+1)))).filter
       (fun d => d.Coprime (h*N) ∧ (N:ℝ)^((47:ℝ)/100) < ((v*d:ℕ):ℝ))
    vs ⊆ Finset.Icc 1 N ∧ ∀ v ∈ vs, ds v ⊆ Finset.Icc 1 N := by
  dsimp only
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 ≤ Real.log (N:ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_three])
  have hV1 : 1 ≤ V := by
    have : (1:ℝ) ≤ V := (one_le_pow₀ hlog).trans hv
    exact_mod_cast this
  have hWN : W ≤ N := by
    have : (W:ℝ) ≤ N := hw.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
    exact_mod_cast this
  constructor
  · intro v hv'
    obtain ⟨hmem,_⟩ := Finset.mem_filter.mp hv'
    exact Finset.mem_Icc.mpr ⟨hV1.trans (Finset.mem_Icc.mp hmem).1, (Finset.mem_Icc.mp hmem).2.trans hWN⟩
  · intro v _ d hd
    obtain ⟨hmem,_⟩ := Finset.mem_filter.mp hd
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hmem
    exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans ((Nat.div_le_self ..).trans (Nat.sub_le ..))⟩

/-- The complete finite-mass deduction for the frozen cutoffs, with the Moebius(d) coefficient.
Take row v d e = μ(e) times the short logarithmic von-Mangoldt surrogate in the target. -/
theorem outer_from_row (N a h V W r M : ℕ) (K : ℝ) (row : ℕ → ℕ → ℕ → ℝ)
    (hN : 4 ≤ N) (ha : 1 ≤ a) (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hv : Real.log (N:ℝ)^70 ≤ V) (hw : (W:ℝ) ≤ (N:ℝ)^((9:ℝ)/20)) :
    let U := ⌊(N:ℝ)^((1:ℝ)/100)⌋₊
    let vs := (Finset.Icc V W).filter (fun v => v.Coprime N)
    let ds := fun v => (Finset.Icc (U+1) ((N-1)/(a*r*v*(U+1)))).filter
       (fun d => d.Coprime (h*N) ∧ (N:ℝ)^((47:ℝ)/100) < ((v*d:ℕ):ℝ))
    let E := fun v d => (N-1)/(a*r*v*d)
    let es := fun v d => (Finset.Icc (max (U+1) (M/(d*r)+1)) (E v d)).filter
       (fun e => e.Coprime (h*N) ∧ (N:ℝ)^((49:ℝ)/100) < ((v*d*e:ℕ):ℝ))
    (∀ v ∈ vs, ∀ d ∈ ds v, (es v d).Nonempty → (N:ℝ)^((1:ℝ)/100) < (E v d:ℝ) →
      E v d ≤ N → |∑ e ∈ es v d, row v d e| ≤ (E v d:ℝ)*K*(N:ℝ)^(-(1:ℝ)/2000)/(1+Real.log N)^2) →
      |∑ v ∈ vs, ∑ d ∈ ds v, ∑ e ∈ es v d, (ArithmeticFunction.moebius d:ℝ) * row v d e| ≤
         K * (N:ℝ)^((1999:ℝ)/2000) / r := by
  intro U vs ds E es hf
  obtain ⟨hvs,hds⟩ := frozen_index_bounds (a:=a) (h:=h) (r:=r) (U:=U) hN hv hw
  apply outer_budget (N:=N) (a:=a) (r:=r) (K:=K) (by omega) ha hr hK vs ds _ hvs hds
  intro v hv' d hd
  change |∑ e ∈ es v d, (ArithmeticFunction.moebius d:ℝ) * row v d e| ≤
    (E v d:ℝ)*K*(N:ℝ)^(-(1:ℝ)/2000)/(1+Real.log N)^2
  rw [← Finset.mul_sum, abs_mul]
  by_cases he : (es v d).Nonempty
  · obtain ⟨e,he'⟩ := he
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp he').1
    have hcut : U+1 ≤ E v d := (le_max_left _ _).trans (hi.1.trans hi.2)
    have hcast : (N:ℝ)^((1:ℝ)/100) < (E v d:ℝ) := by
      have hfloor := Nat.lt_floor_add_one ((N:ℝ)^((1:ℝ)/100))
      have hfloor' : (N:ℝ)^((1:ℝ)/100) < ((U+1:ℕ):ℝ) := by simpa [U] using hfloor
      exact lt_of_lt_of_le hfloor' (by exact_mod_cast hcut)
    have hEN : E v d ≤ N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
    have hmu : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
    exact (mul_le_of_le_one_left (abs_nonneg _) hmu).trans (hf v hv' d hd ⟨e,he'⟩ hcast hEN)
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, abs_zero, mul_zero]
    positivity

end GoldbachAquilaOuter




/-!
Goldbach community proof, distributed under Apache-2.0.
Source revision a072e191a07007f91e275db3e3d1749b639c61e7 in CGandGameEngineLearner/goldbach-proofs.
Original file lean/Conjectures/Goldbach/LinnikK3EhOnly/MinorDivisorBounds.lean.
The module header has been adapted to this proof package.
-/

namespace DotLatestRows.BundledDivisor

-- Divisor growth adapted from Crescent12138, ArithmeticDivisorConstantsKit, Apache-2.0.

open scoped BigOperators

namespace LinnikK3Outside.MinorDivisorBounds

/-! ### Section 1: Explicit divisor-function growth `τ(n) ≤ C(δ) · n^δ` -/

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hale := hle a (Finset.mem_insert_self a s)
    have hsle := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

private lemma real_prod_le_prod_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ)
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  classical
  have hsplit : ∏ i ∈ t, f i = (∏ i ∈ s, f i) * (∏ i ∈ t \ s, f i) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hst]
  rw [hsplit]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (hst hi)
  have hrem1 : ∏ i ∈ t \ s, f i ≤ 1 :=
    real_prod_le_one (t \ s) f (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  nlinarith

/-- For any prime `p`, exponent `k`, and `δ > 0` with `2 ≤ p ^ δ`, we have `k + 1 ≤ (p ^ k) ^ δ`. -/
theorem prime_pow_divisor_div_rpow_le_one {p k : ℕ} {δ : ℝ} (hp : p.Prime)
    (h2 : (2 : ℝ) ≤ (p : ℝ) ^ δ) :
    ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ δ :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos k)) δ
  rw [div_le_one hpk_pos]
  have hpow : ((p ^ k : ℕ) : ℝ) ^ δ = ((p : ℝ) ^ δ) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm,
      Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  rw [hpow]
  have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        linarith
    exact_mod_cast hnat k
  exact h2k.trans (pow_le_pow_left₀ (by norm_num) h2 k)

/-- Universal per-prime-power divisor ratio bound: for every prime `p`, `k : ℕ`, and `δ > 0`,
`(k + 1) / (p ^ k) ^ δ ≤ 1 + 1 / (δ * log 2)`. -/
theorem prime_pow_divisor_div_rpow_le_const {p k : ℕ} {δ : ℝ} (hp : p.Prime) (hδ : 0 < δ) :
    ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤ 1 + 1 / (δ * Real.log 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogp : Real.log (2 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hden_pos : 0 < δ * Real.log 2 := mul_pos hδ hlog2
  have hpk_ge : (1 : ℝ) + (k : ℝ) * (δ * Real.log 2) ≤ ((p ^ k : ℕ) : ℝ) ^ δ := by
    have heq : ((p ^ k : ℕ) : ℝ) ^ δ = Real.exp ((k : ℝ) * δ * Real.log (p : ℝ)) := by
      rw [Nat.cast_pow, Real.rpow_def_of_pos (pow_pos hp_pos k), Real.log_pow]
      ring_nf
    rw [heq]
    have h1 := Real.add_one_le_exp ((k : ℝ) * δ * Real.log (p : ℝ))
    have h2 : (k : ℝ) * (δ * Real.log 2) ≤ (k : ℝ) * δ * Real.log (p : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : (k : ℝ) * (δ * Real.log 2) = ((k : ℝ) * δ) * Real.log 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hlogp (mul_nonneg hk0 hδ.le)
    linarith
  have h1_pos : (0 : ℝ) < 1 + (k : ℝ) * (δ * Real.log 2) := by positivity
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ δ := lt_of_lt_of_le h1_pos hpk_ge
  have hstep1 : ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤
      ((k + 1 : ℕ) : ℝ) / (1 + (k : ℝ) * (δ * Real.log 2)) :=
    div_le_div_of_nonneg_left (by positivity) h1_pos hpk_ge
  refine hstep1.trans ?_
  rw [div_le_iff₀ h1_pos]
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hmul : (1 + 1 / (δ * Real.log 2)) * (1 + (k : ℝ) * (δ * Real.log 2)) =
      1 + (k : ℝ) + (k : ℝ) * (δ * Real.log 2) + 1 / (δ * Real.log 2) := by
    field_simp [hden_pos.ne']
    ring
  rw [hmul]
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) * (δ * Real.log 2) + 1 / (δ * Real.log 2) := by positivity
  linarith

/-- Explicit subpolynomial divisor bound: for every `δ > 0`, there is `C > 0` such that
`n.divisors.card ≤ C * n ^ δ` for all `n ≥ 1`. -/
theorem divisor_card_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let B : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊
  let S : Finset ℕ := (Finset.Icc 2 B).filter Nat.Prime
  let K : ℝ := 1 + 1 / (δ * Real.log 2)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    have : 0 ≤ 1 / (δ * Real.log 2) := by positivity
    linarith
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨K ^ S.card, pow_pos hKpos S.card, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hnpos δ
  rw [← div_le_iff₀ hrpow_pos]
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
  have hn_rpow : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ δ := by
    have hfac := Nat.prod_factorization_pow_eq_self hn0
    have hprod : (n.factorization.prod fun p k => p ^ k) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [Finsupp.prod, Nat.support_factorization]
    rw [hprod] at hfac
    conv_lhs => rw [← hfac]
    rw [Nat.cast_prod]
    have hprod_rpow : ∀ (t : Finset ℕ) (g : ℕ → ℝ), (∀ x ∈ t, 0 ≤ g x) →
        (∏ x ∈ t, g x) ^ δ = ∏ x ∈ t, (g x) ^ δ := by
      intro t g hg
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hg a (Finset.mem_insert_self a t))
            (Finset.prod_nonneg fun x hx => hg x (Finset.mem_insert_of_mem hx)),
          ih fun x hx => hg x (Finset.mem_insert_of_mem hx)]
    exact hprod_rpow _ _ (fun p _ => Nat.cast_nonneg _)
  rw [hcard, hn_rpow, ← Finset.prod_div_distrib]
  let f : ℕ → ℝ := fun p =>
    ((n.factorization p + 1 : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) ^ δ
  change ∏ p ∈ n.primeFactors, f p ≤ K ^ S.card
  have hf_nonneg : ∀ p ∈ n.primeFactors, 0 ≤ f p := fun p _ => by
    dsimp only [f]; positivity
  have hsplit : ∏ p ∈ n.primeFactors, f p =
      (∏ p ∈ n.primeFactors ∩ S, f p) * (∏ p ∈ n.primeFactors \ S, f p) := by
    rw [← Finset.prod_union disjoint_inf_sdiff, Finset.union_comm, Finset.sdiff_union_inter]
  rw [hsplit]
  have htail : ∏ p ∈ n.primeFactors \ S, f p ≤ 1 := by
    refine real_prod_le_one _ _ (fun p hp => hf_nonneg p (Finset.mem_sdiff.mp hp).1) fun p hp => ?_
    have hpmem : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hp).1
    have hpnotS : p ∉ S := (Finset.mem_sdiff.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hgtB : B < p := by
      by_contra hle
      have hle' : p ≤ B := not_lt.mp hle
      exact hpnotS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, hle'⟩, hprime⟩)
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have h1 : (2 : ℝ) ^ (1 / δ) ≤ (B : ℝ) := Nat.le_ceil _
      have h2 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgtB.le
      have h3 : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := h1.trans h2
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h3 hδ.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at h4
    exact prime_pow_divisor_div_rpow_le_one hprime h2le
  have hhead : ∏ p ∈ n.primeFactors ∩ S, f p ≤ K ^ S.card := by
    have h1 : ∏ p ∈ n.primeFactors ∩ S, f p ≤ ∏ _p ∈ n.primeFactors ∩ S, K := by
      refine real_prod_le_prod _ _ _ (fun p hp => hf_nonneg p (Finset.mem_inter.mp hp).1) fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
      exact prime_pow_divisor_div_rpow_le_const hprime hδ
    rw [Finset.prod_const] at h1
    have hcard_le : (n.primeFactors ∩ S).card ≤ S.card :=
      Finset.card_le_card Finset.inter_subset_right
    exact h1.trans (pow_le_pow_right₀ hK1 hcard_le)
  have hhead_nn : 0 ≤ ∏ p ∈ n.primeFactors ∩ S, f p :=
    Finset.prod_nonneg fun p hp => hf_nonneg p (Finset.mem_inter.mp hp).1
  calc (∏ p ∈ n.primeFactors ∩ S, f p) * (∏ p ∈ n.primeFactors \ S, f p)
      ≤ (∏ p ∈ n.primeFactors ∩ S, f p) * 1 := mul_le_mul_of_nonneg_left htail hhead_nn
    _ = ∏ p ∈ n.primeFactors ∩ S, f p := mul_one _
    _ ≤ K ^ S.card := hhead

end LinnikK3Outside.MinorDivisorBounds
end DotLatestRows.BundledDivisor

namespace DotLatestRows
open Filter Asymptotics
private theorem logpow_nat_eventually (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).bound (by norm_num : (0:ℝ) < 1)
  have hn := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [hn, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hp : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hp k),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) s), one_mul] using hN

theorem absorb (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ h Z E : ℕ, 1 ≤ h → (h : ℝ) ≤ (Real.log (N : ℝ))^15 →
        (Z : ℝ) ≤ (N : ℝ)^(1/1000 : ℝ) → (N : ℝ)^(1/100 : ℝ) ≤ (E : ℝ) →
        ((Z : ℝ) * ((h*N).divisors.card : ℝ) * (2*K) * (E : ℝ)^(3/4 : ℝ) *
          (1+Real.log (N : ℝ))^2)
        ≤ (E : ℝ) * C * (N : ℝ)^(-1/2000 : ℝ) / (1+Real.log (N : ℝ))^2 := by
  obtain ⟨D, hD, hτ⟩ := BundledDivisor.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow
    (by norm_num : (0 : ℝ) < 1/4000)
  refine ⟨32*K*D, by positivity, ?_⟩
  have hh15 := logpow_nat_eventually 15 (by norm_num : (0:ℝ)<1)
  have hh4 := logpow_nat_eventually 4 (by norm_num : (0:ℝ)<1/2000)
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 ((hh15.and hh4).and hlog)
  refine ⟨N₀, ?_⟩
  intro N hNN hN4 h Z E hh hh' hZ hE
  obtain ⟨⟨hl15,hl4⟩,hl1⟩ := hN₀ N hNN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hhN : (h : ℝ) ≤ (N : ℝ) := by simpa using hh'.trans hl15
  have hτ' : (((h*N).divisors.card : ℕ) : ℝ) ≤ D * (N : ℝ)^(1/2000 : ℝ) := by
    apply (hτ (h*N) (Nat.mul_pos (by omega) (by omega))).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    rw [Nat.cast_mul]
    calc ((h:ℝ)*(N:ℝ)) ^ (1/4000 : ℝ) ≤ ((N:ℝ)*(N:ℝ)) ^ (1/4000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hhN hNpos.le) (by norm_num)
      _ = (N:ℝ) ^ (1/2000 : ℝ) := by
        rw [Real.mul_rpow hNpos.le hNpos.le, ← Real.rpow_add hNpos]
        norm_num
  have hlog4 : (1+Real.log (N:ℝ))^4 ≤ 16 * (N:ℝ)^(1/2000 : ℝ) := by
    calc (1+Real.log (N:ℝ))^4 ≤ (2 * Real.log (N:ℝ))^4 :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 16*(Real.log (N:ℝ))^4 := by ring
      _ ≤ _ := by gcongr
  have hquarter : (N:ℝ)^(1/400 : ℝ) ≤ (E:ℝ)^(1/4 : ℝ) := by
    calc (N:ℝ)^(1/400 : ℝ) = ((N:ℝ)^(1/100 : ℝ))^(1/4 : ℝ) := by
          rw [← Real.rpow_mul hNpos.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hE (by norm_num)
  have hEpos : (0:ℝ) < E := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hE
  have hNexp : (N:ℝ)^(1/1000 : ℝ) * (N:ℝ)^(1/2000 : ℝ) * (N:ℝ)^(1/2000 : ℝ) =
      (N:ℝ)^(1/400 : ℝ) * (N:ℝ)^(-1/2000 : ℝ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  have hEexp : (E:ℝ)^(3/4 : ℝ) * (E:ℝ)^(1/4 : ℝ) = E := by
    rw [← Real.rpow_add hEpos]; norm_num
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1+Real.log (N:ℝ)))).2
  calc
    _ = (2*K) * (E:ℝ)^(3/4 : ℝ) * ((Z:ℝ) * ((h*N).divisors.card : ℝ) * (1+Real.log (N:ℝ))^4) := by ring
    _ ≤ (2*K) * (E:ℝ)^(3/4 : ℝ) *
        ((N:ℝ)^(1/1000 : ℝ) * (D*(N:ℝ)^(1/2000 : ℝ)) * (16*(N:ℝ)^(1/2000 : ℝ))) := by gcongr
    _ = (32*K*D) * (E:ℝ)^(3/4 : ℝ) * ((N:ℝ)^(1/400 : ℝ) * (N:ℝ)^(-1/2000 : ℝ)) := by
      rw [← hNexp]; ring
    _ ≤ (32*K*D) * (E:ℝ)^(3/4 : ℝ) * ((E:ℝ)^(1/4 : ℝ) * (N:ℝ)^(-1/2000 : ℝ)) := by gcongr
    _ = ((E:ℝ)^(3/4 : ℝ) * (E:ℝ)^(1/4 : ℝ)) * (32*K*D) * (N:ℝ)^(-1/2000 : ℝ) := by ring
    _ = _ := by rw [hEexp]
end DotLatestRows

namespace DotAquilaFinal
open Finset AquilaInner DotAquilaEnvelope
theorem frozen_from_raw
    (hRaw : ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧ ∀ x α : ℝ, x0 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, coeff n α‖ ≤ C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ))
    (hRow : ∀ (N H m A E Z : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hH : H ≠ 0) (hA : 1 ≤ A) (_hP : ∀ e f, e ≤ f → P e → P f) (_hm : m*E < N)
    (B : ℝ) (_hB : 0 ≤ B)
    (_henv : ∀ a b : ℕ, 1 ≤ a → b ≤ E → ∀ α : ℝ, ‖∑ e ∈ Icc a b, muC e * Complex.exp (2 * Real.pi * Complex.I * (((e:ℝ)*α:ℝ):ℂ))‖ ≤ B),
    |∑ e ∈ (Icc A E).filter (fun e => e.Coprime H ∧ P e), (ArithmeticFunction.moebius e : ℝ)*shortR Z (N-m*e)| ≤
    (Z:ℝ) * (H.divisors.card:ℝ) * B * Real.log N) : by
  classical
  exact
    let Lshort := fun (Z n : ℕ) =>
      ∑ k ∈ n.divisors.filter (fun k => k ≤ Z),
        (ArithmeticFunction.moebius k : ℝ) * Real.log ((n/k : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let Z := ⌊(N : ℝ)^(1/1000 : ℝ)⌋₊
      ∀ a h V W r : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ r → r.Coprime h → (r : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        |∑ v ∈ (Finset.Icc V W).filter (fun v => v.Coprime N),
          ∑ d ∈ (Finset.Icc (U+1) ((N-1)/(a*r*v*(U+1)))).filter
            (fun d => d.Coprime (h*N) ∧ (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
          ∑ e ∈ (Finset.Icc (max (U+1) (M/(d*r)+1)) ((N-1)/(a*r*v*d))).filter
            (fun e => e.Coprime (h*N) ∧ (N : ℝ)^(49/100 : ℝ) < ((v*d*e : ℕ) : ℝ)),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
              Lshort Z (N-a*r*v*d*e)| ≤ C * (N : ℝ)^(1999/2000 : ℝ) / (r : ℝ) := by
  classical
  obtain ⟨K,hK,hEnv⟩ := DotAquilaEnvelope.uniformMuEnvelope hRaw
  obtain ⟨C,hC,N₀,hAbs⟩ := DotLatestRows.absorb K hK
  dsimp only
  refine ⟨C,hC,max 4 N₀,le_max_left _ _,?_⟩
  intro N hN _heven a h V W r ha hh _hdvd _hcop _haL hhL hv _hVW hw hr _hrH _hrN
  have hN4 : 4 ≤ N := (le_max_left ..).trans hN
  have hNN : N₀ ≤ N := (le_max_right ..).trans hN
  let U := ⌊(N:ℝ)^((1:ℝ)/100)⌋₊
  let M := ⌊(N:ℝ)^((11:ℝ)/20)⌋₊
  let Z := ⌊(N:ℝ)^((1:ℝ)/1000)⌋₊
  let row := fun (v d e : ℕ) => (ArithmeticFunction.moebius e : ℝ) *
      AquilaInner.shortR Z (N - a*r*v*d*e)
  have hres := GoldbachAquilaOuter.outer_from_row N a h V W r M C row hN4 ha hr hC.le hv hw
  suffices H : |∑ v ∈ (Finset.Icc V W).filter (fun v => v.Coprime N),
      ∑ d ∈ (Finset.Icc (U+1) ((N-1)/(a*r*v*(U+1)))).filter
        (fun d => d.Coprime (h*N) ∧ (N:ℝ)^((47:ℝ)/100) < ((v*d:ℕ):ℝ)),
      ∑ e ∈ (Finset.Icc (max (U+1) (M/(d*r)+1)) ((N-1)/(a*r*v*d))).filter
        (fun e => e.Coprime (h*N) ∧ (N:ℝ)^((49:ℝ)/100) < ((v*d*e:ℕ):ℝ)),
        (ArithmeticFunction.moebius d:ℝ) * row v d e| ≤ C * (N:ℝ)^((1999:ℝ)/2000) / r by
    simpa only [row, AquilaInner.shortR,U,M,Z,mul_assoc] using H
  apply hres
  intro v _hv d _hd _hne hcut hEN
  let m := a*r*v*d
  let E := (N-1)/m
  let A := max (U+1) (M/(d*r)+1)
  let P := fun e : ℕ => (N:ℝ)^((49:ℝ)/100) < ((v*d*e:ℕ):ℝ)
  let B := 2*K*(E:ℝ)^(3/4:ℝ)*(1+Real.log N)^(3/4:ℝ)
  have hMpos : 0 < (N:ℝ)^((1:ℝ)/100) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0<N)) _
  have hE1 : 1 ≤ E := by
    have hEpos : (0:ℝ) < E := hMpos.trans hcut
    have : 0 < E := by exact_mod_cast hEpos
    omega
  have henv : ∀ i j : ℕ, 1 ≤ i → j ≤ E → ∀ α : ℝ, ‖∑ e ∈ Finset.Icc i j,
      AquilaInner.muC e * Complex.exp (2 * Real.pi * Complex.I * (((e:ℝ)*α:ℝ):ℂ))‖ ≤ B := by
    intro i j _hi hj α
    simpa only [AquilaInner.muC, DotAquilaEnvelope.coeff, Complex.ofReal_intCast, B] using
      hEnv N E i j hN4 hE1 hEN hj α
  have hP (e f : ℕ) (hef : e ≤ f) (he : P e) : P f :=
    lt_of_lt_of_le he (by exact_mod_cast Nat.mul_le_mul_left (v*d) hef)
  have hm : m*E < N := by
    have H := Nat.mul_div_le (N-1) m
    dsimp [E]
    omega
  have Hrow := hRow N (h*N) m A E Z P
    (by exact Nat.mul_ne_zero (by omega) (by omega))
    ((by omega : 1 ≤ U+1).trans (le_max_left _ _)) hP hm
    B (by dsimp [B]; positivity) henv
  have hnlog : 0 ≤ Real.log (N:ℝ) := Real.log_natCast_nonneg _
  have hlogpow : (1+Real.log (N:ℝ))^(3/4:ℝ) ≤ 1+Real.log (N:ℝ) := by
    calc _ ≤ (1+Real.log (N:ℝ))^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
         _ = _ := Real.rpow_one _
  have hnum := hAbs N hNN hN4 h Z E hh hhL
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (le_of_lt hcut)
  refine Hrow.trans (le_trans ?_ hnum)
  dsimp only [B]
  calc
    _ ≤ (Z:ℝ)*((h*N).divisors.card:ℝ)*
        (2*K*(E:ℝ)^(3/4:ℝ)*(1+Real.log N))*(1+Real.log N) := by
        gcongr
        linarith
    _ = _ := by ring
end DotAquilaFinal

theorem AquilaAudited.fromExpsum (hRaw : ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧ ∀ x α : ℝ, x0 ≤ x → ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, DotAquilaEnvelope.coeff n α‖ ≤ C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ (3 / 4 : ℝ)) : (by
  classical
  exact
    let Lshort := fun (Z n : ℕ) =>
      ∑ k ∈ n.divisors.filter (fun k => k ≤ Z),
        (ArithmeticFunction.moebius k : ℝ) * Real.log ((n/k : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let Z := ⌊(N : ℝ)^(1/1000 : ℝ)⌋₊
      ∀ a h V W r : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ r → r.Coprime h → (r : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        |∑ v ∈ (Finset.Icc V W).filter (fun v => v.Coprime N),
          ∑ d ∈ (Finset.Icc (U+1) ((N-1)/(a*r*v*(U+1)))).filter
            (fun d => d.Coprime (h*N) ∧ (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
          ∑ e ∈ (Finset.Icc (max (U+1) (M/(d*r)+1)) ((N-1)/(a*r*v*d))).filter
            (fun e => e.Coprime (h*N) ∧ (N : ℝ)^(49/100 : ℝ) < ((v*d*e : ℕ) : ℝ)),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
              Lshort Z (N-a*r*v*d*e)| ≤ C * (N : ℝ)^(1999/2000 : ℝ) / (r : ℝ)) := DotAquilaFinal.frozen_from_raw hRaw @AquilaInner.row_core
