import Conjectures.TriangleLogSaving.SF9.Energy
import Conjectures.TriangleLogSaving.SF9.Windows

/- Discrete orthogonality avoids a limiting argument at the
   discontinuities of real-start counting functions. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace SquareWindow

def multiples (q H n : ℕ) : ℝ :=
  ∑ m ∈ Ioc n (n+H), if q ∣ m then (1:ℝ) else 0

def unitCoeff (q H k : ℕ) : ℂ :=
  (1/(q:ℂ)) * (ph ((k:ℝ)/q) * geo H ((k:ℝ)/q))

def unitTerm (q H n k : ℕ) := unitCoeff q H k * ph ((k:ℝ)/q*n)

lemma sum_at {R : Type} [AddCommMonoid R] (H n : ℕ) (f : ℕ → R) :
    ∑ m ∈ Ioc n (n+H), f m = ∑ j ∈ range H, f (n+1+j) := by
  rw [show Ioc n (n+H) = Ico (n+1) (n+1+H) by
    ext; simp only [mem_Ioc,mem_Ico]; omega, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

lemma orth_count {q : ℕ} (hq : 0 < q) (m : ℕ) :
    Complex.ofReal (if q ∣ m then (1:ℝ) else 0) =
      ∑ k ∈ range q, (1/(q:ℂ)) * ph ((k:ℝ)/q * m) := by
  rw [← mul_sum]
  have heq : ∑ k ∈ range q, ph ((k:ℝ)/q*m) = geo q ((m:ℝ)/q) := by
    unfold geo
    exact sum_congr rfl (fun k _ => congrArg ph (by ring))
  rw [heq,geo_orth hq m]
  split_ifs <;> simp [show (q:ℂ) ≠ 0 by exact_mod_cast hq.ne']

lemma multiples_eq {q : ℕ} (hq : 0 < q) (H n : ℕ) :
    (multiples q H n:ℂ) = ∑ k ∈ range q, unitTerm q H n k := by
  unfold multiples
  rw [sum_at,Complex.ofReal_sum]
  simp_rw [orth_count hq]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  unfold unitTerm unitCoeff geo
  rw [mul_sum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [show (k:ℝ)/q * ((n+1+j:ℕ):ℝ) =
    (k:ℝ)/q*n + ((k:ℝ)/q + (k:ℝ)/q*j) by push_cast;ring,ph_add,ph_add]
  ring

lemma zero_mode (q H n : ℕ) : unitTerm q H n 0 = ((H:ℝ)/q:ℝ) := by
  simp [unitTerm,unitCoeff,geo,ph_zero,div_eq_mul_inv,mul_comm]

lemma reflect_mode {q k : ℕ} (hq : 0 < q) (hk : k ≤ q) (H n : ℕ) :
    unitTerm q H n (q-k) = conj (unitTerm q H n k) := by
  have h (j : ℕ) : ph (((q-k:ℕ):ℝ)/q*j) = conj (ph ((k:ℝ)/q*j)) := by
    rw [Nat.cast_sub hk,sub_div,div_self (by positivity : (q:ℝ) ≠ 0),
      sub_mul,one_mul,ph_sub,ph_nat,one_mul]
  have h' : ph (((q-k:ℕ):ℝ)/q) = conj (ph ((k:ℝ)/q)) := by simpa using h 1
  unfold unitTerm unitCoeff geo
  simp only [h,h',map_mul,map_div₀,map_one,map_natCast,map_sum]

lemma split_modes {q N : ℕ} (hq : 0 < q) (hn : q ≤ N) (f : ℕ → ℂ) :
    ∑ k ∈ range q, f k = f 0 + ((∑ k ∈ Icc 1 N with 2*k ≤ q, f k)
      + ∑ k ∈ Icc 1 N with 2*k < q, f (q-k)) := by
  rw [← add_sum_erase _ _ (mem_range.mpr hq), ← sum_filter_add_sum_filter_not
    ((range q).erase 0) (fun k => 2*k ≤ q)]
  congr 2
  · apply sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [mem_filter,mem_erase,mem_range,mem_Icc]
    omega
  · symm
    apply sum_bij (fun k _ => q-k)
    · intro k hk
      simp only [mem_filter,mem_erase,mem_range,mem_Icc] at hk ⊢
      omega
    · intro i hi j hj heq
      simp only [mem_filter,mem_Icc] at hi hj
      omega
    · intro k hk
      refine ⟨q-k,?_,?_⟩ <;> simp only [mem_filter,mem_erase,mem_range,mem_Icc] at hk ⊢ <;> omega
    · intros; rfl

lemma centered_modes {q N : ℕ} (hq : 0 < q) (hn : q ≤ N) (H n : ℕ) :
    ((multiples q H n - (H:ℝ)/q : ℝ):ℂ) =
      (∑ k ∈ Icc 1 N with 2*k ≤ q, unitTerm q H n k) +
      conj (∑ k ∈ Icc 1 N with 2*k < q, unitTerm q H n k) := by
  rw [Complex.ofReal_sub,multiples_eq hq,split_modes hq hn,zero_mode,add_sub_cancel_left,map_sum]
  rw [add_right_inj]
  apply sum_congr rfl
  intro k hk
  exact reflect_mode hq (by have := (mem_filter.mp hk).2; omega) H n


def muR (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)

def centered (d H n : ℕ) :=
  muR d * (multiples (d^2) H n - (H:ℝ)/(d:ℝ)^2)

def coeff (H : ℕ) (p : ℕ × ℕ) :=
  (muR p.1:ℂ) * unitCoeff (p.1^2) H p.2

def lower (D : ℕ) := {p ∈ box D (D^2) | 2*p.2 ≤ p.1^2}
def upper (D : ℕ) := {p ∈ box D (D^2) | 2*p.2 < p.1^2}

lemma unitCoeff_bound {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hle : 2*k ≤ d^2) (H : ℕ) :
    ‖unitCoeff (d^2) H k‖ ≤ amp H (d,k) := by
  have hd₀ : 0 < (d:ℝ) := by positivity
  have hk₀ : 0 < (k:ℝ) := by positivity
  have hpos : 0 < (k:ℝ)/(d:ℝ)^2 := by positivity
  have hx : |(k:ℝ)/(d:ℝ)^2| ≤ 1/2 := by
    rw [abs_of_pos hpos]
    exact freq_le (p := (d,k)) hd hle
  have hb := geo_bound H hpos.ne' hx
  rw [abs_of_pos hpos] at hb
  unfold unitCoeff amp
  dsimp only
  rw [norm_mul,norm_div,norm_one,Complex.norm_natCast,norm_mul,ph_norm,one_mul,Nat.cast_pow]
  apply le_min
  · apply (mul_le_mul_of_nonneg_left (geo_count H _) (by positivity : 0 ≤ 1/(d:ℝ)^2)).trans
    exact le_of_eq (by ring)
  · apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1/(d:ℝ)^2)).trans
    exact le_of_eq (by field_simp)

lemma coeff_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hle : 2*k ≤ d^2) (H : ℕ) :
    ‖coeff H (d,k)‖ ≤ amp H (d,k) := by
  unfold coeff
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (muAbs d)).trans (unitCoeff_bound hd hk hle H)

lemma wave_expand (D H n : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    wave {p ∈ box D (D^2) | P p.1 p.2} (coeff H) n =
      ∑ d ∈ Icc 1 D, (muR d:ℂ) *
        ∑ k ∈ Icc 1 (D^2) with P d k, unitTerm (d^2) H n k := by
  unfold wave box
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro d _
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro k _
  dsimp only
  simp only [mul_ite,mul_zero,coeff,freq,unitTerm,Nat.cast_pow,mul_assoc]

lemma small_eq (D H n : ℕ) :
    ((∑ d ∈ Icc 1 D, centered d H n:ℝ):ℂ) =
      wave (lower D) (coeff H) n + conj (wave (upper D) (coeff H) n) := by
  unfold lower upper
  rw [wave_expand D H n (fun d k => 2*k ≤ d^2),
    wave_expand D H n (fun d k => 2*k < d^2),map_sum,← sum_add_distrib,Complex.ofReal_sum]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd,hD⟩ := mem_Icc.mp hd
  unfold centered
  rw [Complex.ofReal_mul,← Nat.cast_pow,centered_modes (N:=D^2) (by positivity) (by gcongr) H n,
    mul_add,map_mul,Complex.conj_ofReal]


lemma small_discrete {D H M : ℕ} {X : ℝ}
    (hX : 2 ≤ X) (hH : 1 ≤ H) (hHX : (H:ℝ) ≤ X)
    (hD : 1 ≤ D) (hDX : (D:ℝ) ≤ Real.sqrt H * X^(4/100:ℝ)) (hM : (M:ℝ) ≤ 3*X) :
    ∑ n ∈ range M, (∑ d ∈ Icc 1 D, centered d H n)^2 ≤
      (4*smallC) * budget X H := by
  have hw (S : Finset (ℕ × ℕ)) (hs : S ⊆ box D (D^2)) (hp : ∀ p ∈ S, 2*p.2 ≤ p.1^2) :
      ∑ n ∈ range M, ‖wave S (coeff H) n‖^2 ≤ smallC * budget X H := by
    apply wave_bound hX (by exact_mod_cast hH) hHX hD hDX hM hs hp
    intro p h
    obtain ⟨⟨hd,_⟩,hk,_⟩ := box_iff.mp (hs h)
    exact coeff_le hd hk (hp p h) H
  have h₁ := hw (lower D) (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)
  have h₂ := hw (upper D) (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2.le)
  calc
    _ ≤ ∑ n ∈ range M, (2*‖wave (lower D) (coeff H) n‖^2 +
        2*‖wave (upper D) (coeff H) n‖^2) := by
      apply sum_le_sum
      intro n _
      rw [← sq_abs,← Real.norm_eq_abs,← Complex.norm_real,small_eq]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      rw [Complex.norm_conj]
      nlinarith [sq_nonneg (‖wave (lower D) (coeff H) n‖ - ‖wave (upper D) (coeff H) n‖)]
    _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]; linarith

end SquareWindow
end
