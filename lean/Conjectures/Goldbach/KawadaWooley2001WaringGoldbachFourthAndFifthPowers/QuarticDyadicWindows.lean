import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.VaughanBlocks
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Bilinear

section
namespace KawadaWooley.Vaughan
open Finset ArithmeticFunction AnalyticNumberTheory.ExponentialSums
noncomputable section

theorem oscillation_eq (k : ℕ) (α x : ℝ) : oscillation k α x = e (α*x^(k+1)) := by
  unfold oscillation KawadaGauss.phase e
  congr 1
  ring

/-- The block with moving hyperbolic cutoffs expressed in the form of the Weyl inequality. -/
theorem block_eq_bilinear (N B : ℕ) (a b : ℕ → ℝ) (k : ℕ) (α : ℝ) :
    block N B a b k α =
      Bilinear.bilinear (k+1) α 0 B (Ioc 0 B) (fun d => N/d) (fun d => B/d)
        (fun m => (a m:ℂ)) (fun d => (b d:ℂ)) := by
  unfold block Bilinear.bilinear
  apply sum_congr rfl
  intro m hm
  have hm' := (mem_Ioc.mp hm).1
  rw [mul_sum]
  let T := (Ioc 0 B).filter (fun d => m ∈ Ioc (N/d) (B/d))
  have he : T = Ioc (N/m) (B/m) := by
    ext d
    by_cases hd : d=0
    · simp [T,hd]
    · have hd' := Nat.pos_of_ne_zero hd
      simp only [T,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hd',Nat.le_div_iff_mul_le hd',
        Nat.div_lt_iff_lt_mul hm',Nat.le_div_iff_mul_le hm',Nat.mul_comm d m]
      exact ⟨fun h => h.2,fun h => ⟨⟨hd',(Nat.le_mul_of_pos_left d hm').trans h.2⟩,h⟩⟩
  rw [← he]
  unfold T
  rw [sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases h : m ∈ Ioc (N/d) (B/d)
  · simp only [h,ite_eq_left,Bilinear.phase,oscillation_eq,Nat.cast_mul]
    ring
  · simp [h,Bilinear.phase]

/-- Schwarz on an actual block in the prime Weyl sum, including its moving endpoints. -/
theorem block_square_bound (N B : ℕ) (a b : ℕ → ℝ) (k : ℕ) (α : ℝ) :
    ‖block N B a b k α‖^2 ≤ (∑ m ∈ Ioc 0 B, |a m|^2) *
      ∑ d ∈ Ioc 0 B, ∑ f ∈ Ioc 0 B, |b d| *|b f| *
        ‖Bilinear.correlation (k+1) α 0 B (fun n => N/n) (fun n => B/n) d f‖ := by
  rw [block_eq_bilinear]
  simpa only [Complex.norm_real,Real.norm_eq_abs] using
    Bilinear.bilinear_square_le (k+1) α 0 B (Ioc 0 B) (fun n => N/n) (fun n => B/n)
      (fun m => (a m:ℂ)) (fun n => (b n:ℂ))

end
end KawadaWooley.Vaughan
end

section
namespace KawadaWooley.Vaughan
open Finset Polynomial AnalyticNumberTheory.ExponentialSums
noncomputable section

/- The rational rescaling argument is adapted from NinePrimeCubes.MinorArcs in the Goldbach proofs repository (Apache-2.0). -/
private theorem scaled_den_le (r : ℚ) (d : ℕ) (hd : 0 < d) :
    (r / (d : ℚ)).den ≤ r.den * d := by
  have hf : r / (d : ℚ) = (r.num : ℚ) / ((r.den * d : ℕ) : ℚ) := by
    rw [Nat.cast_mul, ← div_div, Rat.num_div_den]
  rw [hf]
  have hdvd := Rat.den_dvd r.num ((r.den * d : ℕ) : ℤ)
  rw [← Rat.intCast_div_eq_divInt, Int.cast_natCast] at hdvd
  exact Nat.le_of_dvd (Nat.mul_pos r.pos hd) (Int.natCast_dvd_natCast.mp hdvd)

/-- Scaling a minor-arc frequency by a positive integer leaves its Dirichlet approximant
with a large reduced denominator whenever both the scaled error and denominator fit the arc. -/
theorem scaled_approximation {α W : ℝ} {Q D R T : ℕ} (hD : 0 < D) (hR : 0 < R)
    (hQT : D * T ≤ Q) (hW : 1 / ((D : ℝ) * ((R : ℝ) + 1)) ≤ W)
    (hminor : ∀ r : ℚ, r.den ≤ Q → W < |α - (r : ℝ)|) :
    ∃ r : ℚ, T < r.den ∧ r.den ≤ R ∧
      |α * (D : ℝ) - (r : ℝ)| ≤ 1 / (r.den : ℝ)^2 := by
  obtain ⟨r, herror, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le (α * (D : ℝ)) hR
  have hd_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hr_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hr_ge : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hR_ge : (r.den : ℝ) ≤ (R : ℝ) := by exact_mod_cast hden
  refine ⟨r, ?_, hden, herror.trans ?_⟩
  · by_contra! hT
    have hrQ : (r / (D : ℚ)).den ≤ Q :=
      (scaled_den_le r D hD).trans ((Nat.mul_comm r.den D).le.trans
        ((Nat.mul_le_mul_left D hT).trans hQT))
    have hscale : α - ((r / (D : ℚ) : ℚ) : ℝ) = (α * (D : ℝ) - (r : ℝ)) / D := by
      push_cast
      field_simp
    have herror' : |α * (D : ℝ) - (r : ℝ)| ≤ 1 / ((R : ℝ) + 1) := by
      refine herror.trans (one_div_le_one_div_of_le (by positivity) ?_)
      exact le_mul_of_one_le_right (by positivity) hr_ge
    apply (not_lt_of_ge _ (hminor _ hrQ))
    rw [hscale, abs_div, abs_of_pos hd_pos]
    calc
      _ ≤ (1 / ((R : ℝ) + 1)) / (D : ℝ) :=
        div_le_div_of_nonneg_right herror' hd_pos.le
      _ = 1 / ((D : ℝ) * ((R : ℝ) + 1)) := by rw [div_div, mul_comm]
      _ ≤ W := hW
  · apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hR_ge.trans (le_add_of_nonneg_right zero_le_one)) hr_pos.le

/-- Uniform Weyl estimate on each translated, unweighted inner interval of a Type I block. -/
theorem typeI_inner (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α W : ℝ) (Q d R T A L : ℕ), 0 < d → 0 < R → 0 < T → 0 < L →
      d^(k+1)*T ≤ Q → 1/((d:ℝ)^(k+1)*((R:ℝ)+1)) ≤ W →
      (∀ r : ℚ, r.den ≤ Q → W < |α-(r:ℝ)|) →
      ‖∑ n ∈ Ioc A (A+L), oscillation k α (d*n : ℕ)‖ ≤
        C*(L:ℝ)^(1+ε)*((T:ℝ)⁻¹+(L:ℝ)⁻¹+(R:ℝ)*(L:ℝ)^(-((k+1:ℕ):ℝ)))^((2:ℝ)^(-(k:ℤ))) := by
  obtain ⟨C,hC,hweyl⟩ := weyl_inequality (k := k+1) (by omega) hε
  refine ⟨C,hC,?_⟩
  intro α W Q d R T A L hd hR hT hL hQT hW hminor
  obtain ⟨r,hlo,hhi,hr⟩ := scaled_approximation (pow_pos hd (k+1)) hR hQT
    (by simpa only [Nat.cast_pow] using hW) hminor
  let F := Polynomial.monomial (k+1) (α*(d:ℝ)^(k+1))
  have happrox : |F.coeff (k+1) - (r.num:ℝ)/r.den| ≤ 1/(r.den:ℝ)^2 := by
    rw [← Rat.cast_def]
    simpa [F] using hr
  have h := hweyl F (natDegree_monomial_le _) r.num r.den r.pos r.reduced happrox A L hL
  have hphase n : oscillation k α (d*n : ℕ) = e (F.eval (n:ℝ)) := by
    rw [oscillation_eq]
    simp only [F,eval_monomial,Nat.cast_mul,mul_pow,mul_assoc]
  simp only [hphase]
  apply h.trans
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hlo' : (T:ℝ) ≤ r.den := by exact_mod_cast hlo.le
  have hhi' : (r.den:ℝ) ≤ R := by exact_mod_cast hhi
  simp only [Nat.cast_succ, show (1 : ℤ)-((k:ℤ)+1) = -(k:ℤ) by ring]
  gcongr

/-- Bounding the logarithmically weighted inner rows costs only the logarithm of the endpoint. -/
theorem log_inner_of_unweighted {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b)
    (z : ℕ → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ t, a ≤ t → t ≤ b → ‖∑ n ∈ Ioc a t, z n‖ ≤ E) :
    ‖∑ n ∈ Ioc a b, (Real.log n:ℂ)*z n‖ ≤ 2*Real.log b*E := by
  let w (n : ℕ) := max 0 (Real.log b - Real.log n)
  have hlb : 0 ≤ Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast hb)
  have hln (n : ℕ) : 0 ≤ Real.log (n:ℝ) := by
    obtain rfl|hn := Nat.eq_zero_or_pos n
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hn)
  have hmono (u v : ℕ) (huv : u ≤ v) : Real.log (u:ℝ) ≤ Real.log (v:ℝ) := by
    obtain rfl|hu := Nat.eq_zero_or_pos u
    · simpa using hln v
    · exact Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huv)
  have hw := KawadaWooley.abel_nonincreasing hab w z (fun n _ => le_max_left _ _)
    (fun n _ => max_le_max_left 0 (sub_le_sub_left (hmono n (n+1) (by omega)) _)) h
  have he : (∑ n ∈ Ioc a b, (Real.log n:ℂ)*z n) =
      (Real.log b:ℂ)*(∑ n ∈ Ioc a b, z n) - ∑ n ∈ Ioc a b, (w n:ℂ)*z n := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [show w n = Real.log b - Real.log n from max_eq_right (sub_nonneg.mpr (hmono n b (mem_Ioc.mp hn).2))]
    push_cast
    ring
  have hwa : w a ≤ Real.log b := max_le hlb (sub_le_self _ (hln a))
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlb]
  calc
    _ ≤ Real.log b*E + w a*E := add_le_add (mul_le_mul_of_nonneg_left (h b hab le_rfl) hlb) hw
    _ ≤ Real.log b*E + Real.log b*E := add_le_add_right (mul_le_mul_of_nonneg_right hwa hE) _
    _ = _ := by ring

end
end KawadaWooley.Vaughan
end

section
namespace KawadaWooley.Vaughan
open Finset AnalyticNumberTheory.ExponentialSums
noncomputable section

/-- Quartic exponential sum with two independent cutoffs and a product in (P,B]. -/
def rectangle (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc X Y, ∑ n ∈ Ioc U V, if P < m*n ∧ m*n ≤ B then
    a m*b n*e (α*((m:ℝ)*n)^4) else 0

/-- Orient the sum exactly as the large-factor bilinear form, with natural division endpoints. -/
theorem rectangle_eq_bilinear (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) :
    rectangle P B X Y U V α a b = KawadaWooley.Bilinear.bilinear 4 α X Y (Ioc U V)
      (fun n => P/n) (fun n => B/n) a b := by
  unfold rectangle KawadaWooley.Bilinear.bilinear
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn' : 0 < n := (Nat.zero_le U).trans_lt (mem_Ioc.mp hn).1
  simp only [KawadaWooley.Bilinear.phase,mem_Ioc,Nat.div_lt_iff_lt_mul hn',Nat.le_div_iff_mul_le hn']
  split_ifs <;> simp [mul_assoc]

/-- Interchange row and column weights while retaining both sharp product boundaries. -/
theorem rectangle_transpose (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) :
    rectangle P B X Y U V α a b = rectangle P B U V X Y α b a := by
  unfold rectangle
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  rw [Nat.mul_comm m n,mul_comm (m:ℝ) n,mul_comm (a m) (b n)]

/-- The product bounds force the small variable into P/Y < n ≤ B/(X+1). -/
theorem rectangle_clip (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) :
    rectangle P B X Y U V α a b =
      rectangle P B X Y (max U (P/Y)) (min V (B/(X+1))) α a b := by
  unfold rectangle
  apply sum_congr rfl
  intro m hm
  symm
  apply sum_subset (Ioc_subset_Ioc (le_max_left ..) (min_le_left ..))
  intro n hn hbad
  by_cases h : P < m*n ∧ m*n≤B
  · exfalso
    apply hbad
    have hm' := mem_Ioc.mp hm
    have hn' := mem_Ioc.mp hn
    have hY : 0 < Y := by omega
    apply mem_Ioc.mpr
    constructor
    · apply max_lt hn'.1
      exact (Nat.div_lt_iff_lt_mul hY).2 ((h.1.trans_le (Nat.mul_le_mul_right n hm'.2)).trans_eq (Nat.mul_comm Y n))
    · apply le_min hn'.2
      apply (Nat.le_div_iff_mul_le (by omega)).2
      simpa only [Nat.mul_comm n (X+1)] using (Nat.mul_le_mul_right n hm'.1).trans h.2
  · simp only [if_neg h]

theorem rectangle_split {P B X Y Z U V : ℕ} (hXY : X ≤ Y) (hYZ : Y ≤ Z)
    (α : ℝ) (a b : ℕ → ℂ) : rectangle P B X Z U V α a b =
      rectangle P B X Y U V α a b + rectangle P B Y Z U V α a b :=
  (sum_Ioc_consecutive _ hXY hYZ).symm

private theorem dyadic_bound_aux (f : ℕ → ℂ) {E : ℝ} (hE : 0 ≤ E) (j : ℕ)
    (X Y : ℕ) (hX : 0 < X) (hY : Y ≤ 2^j*X)
    (h : ∀ m b : ℕ, X ≤ m → m < b → b ≤ min Y (2*m) → ‖∑ n ∈ Ioc m b, f n‖ ≤ E) :
    ‖∑ n ∈ Ioc X Y, f n‖ ≤ (j:ℝ)*E := by
  induction j generalizing X with
  | zero =>
    have hy : Y ≤ X := by simpa using hY
    simp [Ioc_eq_empty_of_le hy]
  | succ j ih =>
    by_cases hlo : Y ≤ X
    · simp [Ioc_eq_empty_of_le hlo]; positivity
    by_cases hsmall : Y ≤ 2*X
    · apply (h X Y le_rfl (lt_of_not_ge hlo) (le_min le_rfl hsmall)).trans
      apply le_mul_of_one_le_left hE
      exact_mod_cast Nat.succ_pos j
    have hxy : X ≤ 2*X := by omega
    have hcut : 2*X < Y := lt_of_not_ge hsmall
    have hb : Y ≤ 2^j*(2*X) := by simpa only [pow_succ,Nat.mul_assoc] using hY
    have hleft := h X (2*X) le_rfl (by omega) (le_min hcut.le le_rfl)
    have hright := ih (2*X) (by omega) hb (fun m b hm hmb htop => h m b (hxy.trans hm) hmb htop)
    rw [← sum_Ioc_consecutive f hxy hcut.le]
    exact (norm_add_le ..).trans ((add_le_add hleft hright).trans_eq (by push_cast; ring))

/-- Dissect from the actual lower endpoint, including a truncated last interval. -/
theorem dyadic_window_bound (f : ℕ → ℂ) {E : ℝ} (hE : 0 ≤ E) {X Y : ℕ} (hX : 0 < X)
    (h : ∀ m b : ℕ, X ≤ m → m < b → b ≤ min Y (2*m) → ‖∑ n ∈ Ioc m b, f n‖ ≤ E) :
    ‖∑ n ∈ Ioc X Y, f n‖ ≤ ((Nat.log 2 Y+1:ℕ):ℝ)*E := by
  apply dyadic_bound_aux f hE (Nat.log 2 Y+1) X Y hX _ h
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y).le.trans (Nat.le_mul_of_pos_right _ hX)

/-- Each dyadic rectangle has its natural short-column support N < n ≤ 4N,
where N = P/(2m), without changing the cutoffs in the last rectangle. -/
theorem rectangle_dyadic_bound {P B X Y U V : ℕ} (α : ℝ) (a b : ℕ → ℂ) {E : ℝ}
    (hE : 0 ≤ E) (hX : 0 < X)
    (h : ∀ m u : ℕ, X ≤ m → m < u → u ≤ min Y (2*m) →
      ‖KawadaWooley.Bilinear.bilinear 4 α m u (Ioc (max U (P/u)) (min V (B/(m+1))))
        (fun n => P/n) (fun n => B/n) a b‖ ≤ E) :
    ‖rectangle P B X Y U V α a b‖ ≤ ((Nat.log 2 Y+1:ℕ):ℝ)*E := by
  apply dyadic_window_bound _ hE hX
  intro m u hm hu hcut
  change ‖rectangle P B m u U V α a b‖ ≤ E
  rw [rectangle_clip,rectangle_eq_bilinear]
  exact h m u hm hu hcut

/-- Recover the unmasked short-variable sum using its integer-division endpoints. -/
theorem rectangle_full_inner (P B X Y : ℕ) (α : ℝ) (a b : ℕ → ℂ) :
    rectangle P B X Y 0 B α a b = ∑ m ∈ Ioc X Y, a m*∑ n ∈ Ioc (P/m) (B/m),
      b n*e (α*((m:ℝ)*n)^4) := by
  unfold rectangle
  apply sum_congr rfl
  intro m hm
  have hm' : 0 < m := (Nat.zero_le X).trans_lt (mem_Ioc.mp hm).1
  have hf : (Ioc 0 B).filter (fun n : ℕ => P < m*n ∧ m*n ≤ B) = Ioc (P/m) (B/m) := by
    ext n
    simp only [mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hm',Nat.le_div_iff_mul_le hm',Nat.mul_comm n m]
    constructor
    · exact fun h => h.2
    · intro h
      have h1 : 0 < n := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h
      exact ⟨⟨h1,(Nat.le_mul_of_pos_left n hm').trans h.2⟩,h⟩
  rw [mul_sum,←hf,sum_filter]
  apply sum_congr rfl
  intro n _
  split_ifs <;> ring

theorem block_as_rectangle (P B : ℕ) (a b : ℕ → ℝ) (α : ℝ) :
    block P B a b 3 α = rectangle P B 0 B 0 B α (fun n => (a n:ℂ)) (fun n => (b n:ℂ)) := by
  rw [rectangle_full_inner]
  unfold block
  simp only [Finset.mul_sum,oscillation_eq,Nat.cast_mul,show 3+1=4 by rfl,mul_assoc]

theorem rectangle_outer_congr {P B X Y U V : ℕ} {α : ℝ} {a a' b : ℕ → ℂ}
    (h : ∀ m ∈ Ioc X Y, a m = a' m) :
    rectangle P B X Y U V α a b = rectangle P B X Y U V α a' b := by
  apply sum_congr rfl
  intro m hm
  simp only [h m hm]

theorem rectangle_mask_outer {P B X Y U V C D : ℕ} (α : ℝ) (a b : ℕ → ℂ)
    (h : Ioc C D ⊆ Ioc X Y) :
    rectangle P B X Y U V α (fun m => if m ∈ Ioc C D then a m else 0) b =
      rectangle P B C D U V α a b := by
  have hf : (Ioc X Y).filter (fun m => m ∈ Ioc C D) = Ioc C D := by
    ext m
    simp only [mem_filter]
    exact ⟨And.right,fun hm => ⟨h hm,hm⟩⟩
  unfold rectangle
  conv_rhs => rw [←hf,sum_filter]
  apply sum_congr rfl
  intro m hm
  by_cases hi : m ∈ Ioc C D
  · simp only [if_pos hi]
  · simp only [if_neg hi,zero_mul,ite_self,Finset.sum_const_zero]

/-- Restrict a row variable when its weight vanishes off the requested interval. -/
theorem rectangle_support {P B X Y U V C D : ℕ} (α : ℝ) (a b : ℕ → ℂ)
    (h : Ioc C D ⊆ Ioc X Y) (hz : ∀ m ∈ Ioc X Y, m ∉ Ioc C D → a m=0) :
    rectangle P B X Y U V α a b = rectangle P B C D U V α a b := by
  apply (rectangle_outer_congr (a' := fun m => if m ∈ Ioc C D then a m else 0) ?_).trans
    (rectangle_mask_outer α a b h)
  intro m hm
  split_ifs with hi
  · rfl
  · exact hz m hm hi

end
end KawadaWooley.Vaughan
end
