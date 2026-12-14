import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.EnergyRange

/- ShiftSumDefs -/
section

/-! The two-factor model.  The local density vanishes unless the common
factor of the two moduli divides the (signed) displacement. -/

noncomputable section
open MeasureTheory Finset Dwork.Tau.Mean
open scoped FourierTransform SchwartzMap
namespace GBLin.ShiftSum

def actual (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (q v : ℕ) : ℂ :=
  ∑' n : ℤ, if (q : ℤ) ∣ n ∧ (v : ℤ) ∣ n + h then w ((n : ℝ) / X) else 0

def density (h : ℤ) (q v : ℕ) : ℝ :=
  if (q.gcd v : ℤ) ∣ h then (q.gcd v : ℝ) / ((q:ℝ) * v) else 0

def err (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (q v : ℕ) : ℂ :=
  actual w X h q v - (X : ℂ) * (density h q v : ℂ) * (∫ x : ℝ, w x)

def amp (w : 𝓢(ℝ, ℂ)) (u t : ℝ) : ℂ :=
  (𝓕 w) t * Geom.expo (-u * t)

def both (w : 𝓢(ℝ, ℂ)) (u z : ℝ) (a : ℤ) (c d b k : ℕ) : ℂ :=
  amp w u (k * z) * wave a c d k b +
  amp w u (-(k * z)) * wave (-a) c d k b

def scale (X g c d b : ℕ) : ℝ :=
  X / ((g:ℝ) * c * d * b)

def total (F : ℕ → ℕ → ℂ) (L R : ℕ) (α β γ : ℕ → ℂ) : ℂ :=
  ∑ q ∈ Icc 1 L, ∑ a ∈ Icc 1 R, ∑ l ∈ Icc 1 R,
    α q * β a * γ l * F q (a*l)

def block (F : ℕ → ℕ → ℂ) (g Q V U : ℕ) (α β γ : ℕ → ℂ) : ℂ :=
  ∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Dwork.Tau.Recip.units c (V/2) V,
    ∑ b ∈ Dwork.Tau.Recip.units c (U/2) U, α c * β d * γ b * F (g*c) (g*(d*b))

def cut (F : ℕ → ℕ → ℂ) (g L R S : ℕ) (α β γ : ℕ → ℂ) : ℂ :=
  ∑ c ∈ Icc 1 L, ∑ d ∈ Dwork.Tau.Recip.units c 0 R,
    ∑ b ∈ Dwork.Tau.Recip.units c 0 S, α c * β d * γ b * F (g*c) (g*(d*b))

def restricted (F : ℕ → ℕ → ℂ) (L R : ℕ) (α β γ : ℕ → ℂ) : ℂ :=
  ∑ q ∈ Icc 1 L, ∑ a ∈ Icc 1 R, ∑ l ∈ Icc 1 R,
    if a.Coprime l then α q * β a * γ l * F q (a*l) else 0

def Blocked (F : ℕ → ℕ → ℂ) (g Q V U : ℕ) (Y : ℝ) : Prop :=
  ∀ α β γ : ℕ → ℂ,
    (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
    ‖block F g Q V U α β γ‖ ≤ Y

def CutBound (F : ℕ → ℕ → ℂ) (g L R S : ℕ) (Y : ℝ) : Prop :=
  ∀ α β γ : ℕ → ℂ,
    (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
    ‖cut F g L R S α β γ‖ ≤ Y

def TotalBound (F : ℕ → ℕ → ℂ) (L R : ℕ) (Y : ℝ) : Prop :=
  ∀ α β γ : ℕ → ℂ,
    (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
    ‖total F L R α β γ‖ ≤ Y

def tail (F : ℕ → ℕ → ℂ) (L R J : ℕ) : ℝ :=
  ∑ j ∈ Ioc J R, ∑ q ∈ Icc 1 L,
    ∑ a ∈ (Icc 1 R).filter (j ∣ ·), ∑ l ∈ (Icc 1 R).filter (j ∣ ·), ‖F q (a*l)‖

end GBLin.ShiftSum

end

end

/- ShiftSumAbel -/
section

/-! Summation by parts in the single parameter cd. This avoids mixed
derivative estimates, because the outside variables c,d are
tested in the sum of the absolute values of the rows. -/

noncomputable section
open Finset Dwork.Tau Dwork.Tau.Mean
namespace GBLin.ShiftSum

def line (a : ℤ) (H U c d : ℕ) (f : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ Icc 1 H, ∑ b ∈ Recip.units c (U/2) U, f k b * wave a c d k b

def LinesBound (a : ℤ) (Q V H U : ℕ) (Y : ℝ) : Prop :=
  ∀ f : ℕ → ℕ → ℂ, (∀ k b, ‖f k b‖ ≤ 1) →
  (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V, ‖line a H U c d f‖) ≤ Y

theorem card_outer (Q V : ℕ) :
    (∑ c ∈ Ioc (Q/2) Q, (Recip.units c (V/2) V).card) ≤ Q*V := by
  calc
    _ ≤ ∑ _ ∈ Ioc (Q/2) Q, V := sum_le_sum fun c _ => Recip.units_card_le c _ _
    _ ≤ _ := by
      rw [sum_const_nat (fun _ _ => rfl), Nat.card_Ioc]
      exact Nat.mul_le_mul_right V (Nat.sub_le Q _)

theorem lines_of_energy {a : ℤ} {Q V H U : ℕ} {Y : ℝ} (hy : 0 ≤ Y)
    (he : ∀ f : ℕ → ℕ → ℂ, (∀ k b, ‖f k b‖ ≤ 1) →
      energy a Q V H U f ≤ Y^2 * Q * V * (U:ℝ)^2) :
    LinesBound a Q V H U (Y*Q*V*U) := by
  intro f hf
  let s : Finset ((_:ℕ) × ℕ) := (Ioc (Q/2) Q).sigma fun c => Recip.units c (V/2) V
  let z (p : (_:ℕ) × ℕ) := ‖line a H U p.1 p.2 f‖
  have hcard : (s.card:ℝ) ≤ (Q:ℝ)*V := by
    unfold s
    rw [card_sigma]
    exact_mod_cast card_outer Q V
  have hsq : (∑ p ∈ s, z p ^ 2) ≤ energy a Q V H U f := by
    rw [show (∑ p ∈ s, z p ^ 2) =
      ∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V, ‖line a H U c d f‖^2 from
        (sum_sigma' (Ioc (Q/2) Q) (fun c => Recip.units c (V/2) V) (fun c d => ‖line a H U c d f‖^2)).symm]
    exact sum_le_sum fun c _ => sum_le_sum_of_subset_of_nonneg
      (fun d hd => Recip.mem_units.mpr
        ⟨⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (Recip.mem_units.mp hd).1.1,
          (Recip.mem_units.mp hd).1.2⟩, (Recip.mem_units.mp hd).2⟩)
      (fun _ _ _ => sq_nonneg _)
  rw [sum_sigma' _ (fun c => Recip.units c (V/2) V)]
  change ∑ p ∈ s, z p ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) z
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  calc
    _ ≤ (s.card:ℝ) * ∑ p ∈ s, z p ^ 2 := hcs
    _ ≤ (Q*V:ℝ) * (Y^2 * Q * V * (U:ℝ)^2) :=
      mul_le_mul hcard (hsq.trans (he _ hf)) (by positivity) (by positivity)
    _ = _ := by ring

theorem LinesBound.apply {a : ℤ} {Q V H U : ℕ} {Y B : ℝ}
    (he : LinesBound a Q V H U Y) (hB : 0 < B)
    (f : ℕ → ℕ → ℂ) (hf : ∀ k ≤ H, ∀ b : ℕ, U/2 < b → ‖f k b‖ ≤ B) :
    (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V, ‖line a H U c d f‖) ≤ B * Y := by
  let r (k b : ℕ) := if k ≤ H ∧ U/2 < b then f k b / (B:ℂ) else 0
  have hr : ∀ k b, ‖r k b‖ ≤ 1 := by
    intro k b
    unfold r
    split
    · rename_i h
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
      exact (div_le_one hB).mpr (hf k h.1 b h.2)
    · simp
  have eq : ∀ c d, line a H U c d f = (B:ℂ) * line a H U c d r := by
    intro c d
    unfold line
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have h : k ≤ H ∧ U/2 < b := ⟨(mem_Icc.mp hk).2,(Recip.mem_units.mp hb).1.1⟩
    rw [← mul_assoc, show r k b = f k b / (B:ℂ) from by simp [r,h], mul_div_cancel₀ _ (by exact_mod_cast hB.ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he r hr) hB.le)
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun d _ => le_of_eq ?_
  rw [eq c d, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]

theorem product_region {Q V c d : ℕ}
    (hc : c ∈ Ioc (Q/2) Q) (hd : d ∈ Recip.units c (V/2) V) :
    Q*V ≤ 4*(c*d) ∧ c*d ≤ Q*V := by
  obtain ⟨hc₁,hc₂⟩ := mem_Ioc.mp hc
  obtain ⟨⟨hd₁,hd₂⟩,_⟩ := Recip.mem_units.mp hd
  refine ⟨?_, Nat.mul_le_mul hc₂ hd₂⟩
  have h := Nat.mul_le_mul (show Q ≤ 2*c by omega) (show V ≤ 2*d by omega)
  convert h using 1
  ring

theorem LinesBound.abel {a : ℤ} {Q V H U : ℕ} {Y B D : ℝ}
    (he : LinesBound a Q V H U Y) (hy : 0 ≤ Y) (hB : 0 < B) (hD : 0 < D)
    (f : ℕ → ℕ → ℕ → ℂ)
    (hf : ∀ k ≤ H, ∀ b : ℕ, U/2 < b → ‖f (Q*V) k b‖ ≤ B)
    (hd : ∀ m : ℕ, Q*V ≤ 4*m → ∀ k ≤ H, ∀ b : ℕ, U/2 < b →
      ‖f (m+1) k b - f m k b‖ ≤ D) :
    (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V,
       ‖line a H U c d (f (c*d))‖) ≤ (B + (Q:ℝ)*V*D) * Y := by
  let N := Q*V
  let s := Ico ((N+3)/4) N
  let δ (m k b : ℕ) := f (m+1) k b - f m k b
  have diff (m c d : ℕ) : line a H U c d (f (m+1)) - line a H U c d (f m) =
      line a H U c d (δ m) := by
    simp only [line, δ, sub_mul, sum_sub_distrib]
  have step : ∀ c ∈ Ioc (Q/2) Q, ∀ d ∈ Recip.units c (V/2) V,
      ‖line a H U c d (f (c*d))‖ ≤ ‖line a H U c d (f N)‖ +
        ∑ m ∈ s, ‖line a H U c d (δ m)‖ := by
    intro c hc d hd'
    have hcd : N ≤ 4*(c*d) ∧ c*d ≤ N := product_region hc hd'
    have ht := sum_Ico_sub (fun m => line a H U c d (f m)) hcd.2
    simp only [diff] at ht
    have hin : line a H U c d (f (c*d)) =
        line a H U c d (f N) - ∑ m ∈ Ico (c*d) N, line a H U c d (δ m) := by
      rw [ht, sub_sub_cancel]
    rw [hin]
    apply (norm_sub_le _ _).trans
    gcongr
    apply (norm_sum_le _ _).trans
    exact sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico (show (N+3)/4 ≤ c*d by omega) le_rfl)
      (fun _ _ _ => norm_nonneg _)
  have bound : ∀ m ∈ s, (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V,
      ‖line a H U c d (δ m)‖) ≤ D * Y := by
    intro m hm
    have hm' : (N+3)/4 ≤ m := (mem_Ico.mp hm).1
    exact he.apply hD (δ m) (hd m (show N ≤ 4*m by omega))
  refine (sum_le_sum fun c hc => sum_le_sum (step c hc)).trans ?_
  simp only [sum_add_distrib]
  rw [add_mul]
  refine add_le_add (he.apply hB (f N) hf) ?_
  simp_rw [sum_comm (s := Recip.units _ _ _) (t := s)]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ bound).trans ?_
  rw [nsmul_eq_mul, mul_assoc _ D Y]
  have hc : (s.card:ℝ) ≤ (Q:ℝ)*V := by
    exact_mod_cast (show s.card ≤ Q*V by unfold s N; rw [Nat.card_Ico]; omega)
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end GBLin.ShiftSum

end

end

/- ShiftSumVariation -/
section

/-! On a dyadic block the change of Fourier argument when cd increases
by one is at most 32 times the truncation threshold divided by QV. -/

noncomputable section
open Finset Dwork.Tau Dwork.Tau.Mean
namespace GBLin.ShiftSum

def arg (X g m k b : ℕ) : ℝ := (k:ℝ)*X/(g*m*b:ℝ)

private theorem arg_diff {X g Q V U H : ℕ} {T : ℝ}
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hV : 1 ≤ V)
    (hT : 1 ≤ T) (hH : (H:ℝ)*X ≤ T*Q*V*U*g)
    {m k b : ℕ} (hm : Q*V ≤ 4*m) (hk : k ≤ H) (hb : U/2 < b) :
    |arg X g (m+1) k b - arg X g m k b| ≤ 32*T / (Q*V:ℝ) := by
  have hp : 0 < Q*V := by positivity
  have hm' : (Q:ℝ)*V ≤ 4*(m:ℝ) := by exact_mod_cast hm
  have hb' : (U:ℝ) ≤ 2*b := by exact_mod_cast (show U ≤ 2*b by omega)
  have mpos : 0 < m := by omega
  have bpos : 0 < b := by omega
  have tpos : 0 < T := by linarith
  have hr : arg X g m k b ≤ 8*T := by
    apply (div_le_iff₀ (by positivity : 0 < (g*m*b:ℝ))).mpr
    calc
      (k:ℝ)*X ≤ (H:ℝ)*X := by gcongr
      _ ≤ T*Q*V*U*g := hH
      _ = T*(Q*V)*U*g := by ring
      _ ≤ T*(4*m)*(2*b)*g := by gcongr
      _ = 8*T*(g*m*b) := by ring
  have eq : arg X g m k b - arg X g (m+1) k b = arg X g m k b / ((m:ℝ)+1) := by
    unfold arg
    push_cast
    field_simp
    ring
  rw [abs_sub_comm, eq, abs_of_nonneg (by unfold arg; positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (8*T)*(4*m) := by gcongr
    _ ≤ 32*T*((m:ℝ)+1) := by nlinarith only [tpos]

def coef (X g : ℕ) (γ : ℕ → ℂ) (F : ℝ → ℂ) (m k b : ℕ) : ℂ :=
  (γ b / b) * F (arg X g m k b)

theorem weighted_lines {a : ℤ} {Q V H U X g : ℕ} {Y C T : ℝ}
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hV : 1 ≤ V) (hU : 1 ≤ U)
    (hT : 1 ≤ T) (hH : (H:ℝ)*X ≤ T*Q*V*U*g)
    (hy : 0 ≤ Y) (he : LinesBound a Q V H U (Y*Q*V*U))
    (γ : ℕ → ℂ) (hγ : ∀ b, ‖γ b‖ ≤ 1)
    (hC : 1 ≤ C) (F : ℝ → ℂ) (hf : ∀ t, ‖F t‖ ≤ C)
    (hl : ∀ s t, ‖F s - F t‖ ≤ C * |s-t|) :
    (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V,
       ‖line a H U c d (coef X g γ F (c*d))‖) ≤ 66*C*T*Y*Q*V := by
  have tpos : 0 < T := by linarith
  have cpos : 0 < C := by linarith
  have hc (b : ℕ) (hb : U/2 < b) : ‖γ b / b‖ ≤ 2/(U:ℝ) := by
    have hpos : 0 < b := by omega
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ 1*(U:ℝ) := by gcongr; exact hγ _
      _ ≤ 2*b := by rw [one_mul]; exact_mod_cast (show U ≤ 2*b by omega)
  have hh := he.abel (by positivity) (show 0 < 2/(U:ℝ) * C by positivity)
    (show 0 < 2/(U:ℝ) * (C * (32*T/(Q*V:ℝ))) by positivity) (coef X g γ F)
  refine (hh ?_ ?_).trans ?_
  · intro k _ b hb
    unfold coef
    rw [norm_mul]
    exact mul_le_mul (hc b hb) (hf _) (norm_nonneg _) (by positivity)
  · intro m hm k hk b hb
    unfold coef
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (hc b hb) ((hl _ _).trans (mul_le_mul_of_nonneg_left
      (arg_diff hg hQ hV hT hH hm hk hb) cpos.le)) (norm_nonneg _) (by positivity)
  · calc
      _ = 2*C*Y*Q*V + 64*C*T*Y*Q*V := by field_simp; ring
      _ ≤ 2*C*T*Y*Q*V + 64*C*T*Y*Q*V := by
        gcongr ?_ * Y * (Q:ℝ) * (V:ℝ) + _
        exact le_mul_of_one_le_right (by positivity) hT
      _ = 66*C*T*Y*Q*V := by ring


def shell (Q V U : ℕ) (α β γ : ℕ → ℂ) (P : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V,
    ∑ b ∈ Recip.units c (U/2) U, α c * β d * γ b * P c d b

def tone (a : ℤ) (X g H : ℕ) (F : ℝ → ℂ) (c d b : ℕ) : ℂ :=
  (scale X g c d b:ℂ) * (∑ k ∈ Icc 1 H,
    F (k * scale X g c d b) * wave a c d k b)

private theorem shell_tone_row (a : ℤ) (X g H U : ℕ)
    (α β γ : ℕ → ℂ) (F : ℝ → ℂ) (c d : ℕ) :
    (∑ b ∈ Recip.units c (U/2) U, α c * β d * γ b * tone a X g H F c d b) =
    (α c * β d * (X:ℂ) / (g*c*d:ℂ)) * line a H U c d (coef X g γ F (c*d)) := by
  unfold line
  rw [sum_comm (s := Icc _ _),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold tone
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have harg : arg X g (c*d) k b = (k:ℝ) * scale X g c d b := by
    unfold arg scale
    push_cast
    ring
  unfold coef
  rw [harg]
  generalize F _ = f
  unfold scale
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem shell_tone_bound {a : ℤ} {Q V H U X g : ℕ} {Y C T : ℝ}
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hV : 1 ≤ V) (hU : 1 ≤ U)
    (hT : 1 ≤ T) (hH : (H:ℝ)*X ≤ T*Q*V*U*g)
    (hy : 0 ≤ Y) (he : LinesBound a Q V H U (Y*Q*V*U))
    (α β γ : ℕ → ℂ) (hα : ∀ c, ‖α c‖ ≤ 1) (hβ : ∀ d, ‖β d‖ ≤ 1)
    (hγ : ∀ b, ‖γ b‖ ≤ 1)
    (hC : 1 ≤ C) (F : ℝ → ℂ) (hf : ∀ t, ‖F t‖ ≤ C)
    (hl : ∀ s t, ‖F s - F t‖ ≤ C * |s-t|) :
    ‖shell Q V U α β γ (tone a X g H F)‖ ≤ 264*C*T*Y*X := by
  have hrow := weighted_lines hg hQ hV hU hT hH hy he γ hγ hC F hf hl
  have hpre (c : ℕ) (hc : c ∈ Ioc (Q/2) Q) (d : ℕ) (hd : d ∈ Recip.units c (V/2) V) :
      ‖α c * β d * (X:ℂ) / (g*c*d:ℂ)‖ ≤ 4*X/(Q*V:ℝ) := by
    have cp : 0 < c := (Nat.zero_le _).trans_lt (mem_Ioc.mp hc).1
    have dp : 0 < d := (Nat.zero_le _).trans_lt (Recip.mem_units.mp hd).1.1
    simp only [norm_div, norm_mul, Complex.norm_natCast]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hcd : (Q:ℝ)*V ≤ 4*(c*d:ℝ) := by exact_mod_cast (product_region hc hd).1
    calc
      _ ≤ 1*1*(X:ℝ)*(4*(c*d)) := by gcongr; exact hα _; exact hβ _
      _ = 4*X*(1*c*d:ℝ) := by ring
      _ ≤ 4*X*(g*c*d:ℝ) := by gcongr; exact_mod_cast hg
  calc
    _ ≤ 4*X/(Q*V:ℝ) * (∑ c ∈ Ioc (Q/2) Q, ∑ d ∈ Recip.units c (V/2) V,
        ‖line a H U c d (coef X g γ F (c*d))‖) := by
      unfold shell
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun c hc => ?_)
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      rw [shell_tone_row, norm_mul]
      exact mul_le_mul_of_nonneg_right (hpre c hc d hd) (norm_nonneg _)
    _ ≤ 4*X/(Q*V:ℝ) * (66*C*T*Y*Q*V) :=
      mul_le_mul_of_nonneg_left hrow (by positivity)
    _ = _ := by field_simp; ring

end GBLin.ShiftSum

end

end

/- ShiftSumPoisson -/
section

/-! Poisson summation on a translated and rescaled lattice. We use Mathlib's
Schwartz summation formula, treating the two signs of each frequency together. -/
noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean
open scoped SchwartzMap FourierTransform
namespace GBLin.ShiftSum

private def rescale (w : 𝓢(ℝ, ℂ)) {z : ℝ} (hz : 0 < z) : 𝓢(ℝ, ℂ) :=
  let e : ℝ ≃L[ℝ] ℝ := {
    toFun := fun t => t / z
    invFun := fun t => t * z
    left_inv := fun t => div_mul_cancel₀ t hz.ne'
    right_inv := fun t => mul_div_cancel_right₀ t hz.ne'
    map_add' := fun x y => add_div x y z
    map_smul' := fun x y => by simp only [RingHom.id_apply, smul_eq_mul]; ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e w

private theorem fourier_rescale (w : 𝓢(ℝ, ℂ)) {z : ℝ} (hz : 0 < z) (u : ℝ) :
    (𝓕 (rescale w hz)) u = (z:ℂ) * (𝓕 w) (u*z) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_real_eq, Real.fourier_real_eq, ← Complex.real_smul]
  conv_rhs => lhs; rw [← abs_of_pos hz]
  rw [← Measure.integral_comp_div]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [show (t/z)*(u*z) = t*u by field_simp]
  rfl

private theorem circle_expo (n : ℤ) (x : ℝ) :
    fourier n (x : UnitAddCircle) = Geom.expo (n*x) := by
  rw [fourier_coe_apply, Geom.expo]
  push_cast
  congr 1
  ring

private theorem poisson_full (w : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasSum (fun n : ℤ => (𝓕 w) n * Geom.expo (n*x)) (∑' n : ℤ, w (x+n)) := by
  have hs : Summable (fun n : ℤ => (𝓕 w) n) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 w).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have he : Summable (fun n : ℤ => (𝓕 w) n * Geom.expo (n*x)) := by
    apply Summable.of_norm
    exact hs.norm.congr (fun n => by rw [norm_mul, Geom.norm_expo, mul_one])
  rw [SchwartzMap.tsum_eq_tsum_fourier]
  simp_rw [circle_expo]
  exact he.hasSum

private theorem pair_nonzero {F : ℤ → ℂ} {S : ℂ} (h : HasSum F S) :
    HasSum (fun k : ℕ => if k = 0 then 0 else F k + F (-k)) (S-F 0) := by
  have h' := h.nat_add_neg.sub (hasSum_ite_eq (0 : ℕ) (F 0 + F 0))
  rw [show S + F 0 - (F 0 + F 0) = S - F 0 by ring] at h'
  refine h'.congr_fun fun k => ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

theorem poisson (w : 𝓢(ℝ, ℂ)) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    HasSum (fun k : ℕ => if k = 0 then (0:ℂ) else
      (z:ℂ) * ((𝓕 w) (k * z) * Geom.expo (k * x) +
        (𝓕 w) (-(k * z)) * Geom.expo (-(k * x))))
      ((∑' n : ℤ, w ((x + n) / z)) - (z:ℂ) * (∫ t : ℝ, w t)) := by
  have h₀ : (𝓕 w) 0 = ∫ t : ℝ, w t := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    simp
  have h := pair_nonzero (poisson_full (rescale w hz) x)
  simp only [fourier_rescale, Int.cast_zero, zero_mul, h₀, show Geom.expo 0 = 1 by
    simp [Geom.expo], mul_one] at h
  refine h.congr_fun fun k => ?_
  simp only [Int.cast_natCast, Int.cast_neg, neg_mul, mul_add, mul_assoc]

end GBLin.ShiftSum

end

end

/- ShiftSumCRT -/
section

/-!
Poisson summation on the common progression of two divisibility conditions.
The CRT step uses an integral representative of (h/g) / (d b) modulo c,
so a signed h and the trivial modulus c = 1 need no exceptional phase.
-/

noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean
open scoped SchwartzMap FourierTransform
namespace GBLin.ShiftSum

private theorem crt_residue {c d b : ℕ} [NeZero c] (a : ℤ)
    (hdc : d.Coprime c) (hbc : b.Coprime c) :
    ∃ r : ℤ, (r : ZMod c) = (a:ZMod c) * (d:ZMod c)⁻¹ * (b:ZMod c)⁻¹ ∧
      (↑(d*b:ℕ):ZMod c) * r = a := by
  let u := (a:ZMod c) * (d:ZMod c)⁻¹ * (b:ZMod c)⁻¹
  have hu : (↑(u.val:ℤ) : ZMod c) = u := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨u.val, hu, ?_⟩
  rw [hu, Nat.cast_mul]
  calc
    _ = (a:ZMod c) * ((d:ZMod c) * (d:ZMod c)⁻¹) *
        ((b:ZMod c) * (b:ZMod c)⁻¹) := by unfold u; ring
    _ = _ := by rw [ZMod.coe_mul_inv_eq_one _ hdc, ZMod.coe_mul_inv_eq_one _ hbc, mul_one, mul_one]

private theorem crt_iff {g c v : ℕ} {h r : ℤ} (hg : 1 ≤ g)
    (hgh : (g:ℤ) ∣ h) (hvc : v.Coprime c)
    (hr : (v:ZMod c) * r = ((h / g:ℤ) : ZMod c)) (u : ℤ) :
    (↑(g*c:ℕ):ℤ) ∣ (↑(g*v:ℕ):ℤ) * u - h ↔ (c:ℤ) ∣ u - r := by
  have he : (↑(g*v:ℕ):ℤ) * u - h = g * (v*u - h/g) := by
    rw [Nat.cast_mul, mul_sub, Int.mul_ediv_cancel' hgh, mul_assoc]
  rw [he, Nat.cast_mul, Int.mul_dvd_mul_iff_left (by omega),
    ← ZMod.intCast_eq_intCast_iff_dvd_sub, ← ZMod.intCast_eq_intCast_iff_dvd_sub,
    ← hr, Int.cast_mul, Int.cast_natCast]
  exact ((ZMod.isUnit_iff_coprime _ _).mpr hvc).mul_right_inj

private theorem reindex (F : ℤ → ℂ) {g c v : ℕ} {h r : ℤ}
    (hg : 1 ≤ g) (hc : 1 ≤ c) (hv : 1 ≤ v)
    (hgh : (g:ℤ) ∣ h) (hvc : v.Coprime c)
    (hr : (v:ZMod c) * r = ((h / g:ℤ) : ZMod c)) :
    (∑' n : ℤ, if (↑(g*c:ℕ):ℤ) ∣ n ∧ (↑(g*v:ℕ):ℤ) ∣ n+h then F n else 0) =
      ∑' j : ℤ, F ((↑(g*v:ℕ):ℤ) * (r+c*j) - h) := by
  let f := fun n : ℤ => if (↑(g*c:ℕ):ℤ) ∣ n ∧ (↑(g*v:ℕ):ℤ) ∣ n+h then F n else 0
  let loc := fun j : ℤ => (↑(g*v:ℕ):ℤ) * (r+c*j) - h
  have hinj : Function.Injective loc := by
    intro j k he
    change (↑(g*v:ℕ):ℤ) * (r+c*j) - h = (↑(g*v:ℕ):ℤ) * (r+c*k) - h at he
    have hgv : (↑(g*v:ℕ):ℤ) ≠ 0 := by positivity
    exact mul_left_cancel₀ (by omega : (c:ℤ) ≠ 0)
      (add_left_cancel (mul_left_cancel₀ hgv (sub_left_inj.mp he)))
  have hs : Function.support f ⊆ Set.range loc := by
    intro n hn
    have hd : (↑(g*c:ℕ):ℤ) ∣ n ∧ (↑(g*v:ℕ):ℤ) ∣ n+h := by
      by_contra hh
      exact hn (ite_eq_right hh)
    obtain ⟨u, hu⟩ := hd.2
    have hu' := (crt_iff hg hgh hvc hr u).mp (by rw [← hu, add_sub_cancel_right]; exact hd.1)
    obtain ⟨j, hj⟩ := hu'
    refine ⟨j, ?_⟩
    unfold loc
    rw [← hj, add_sub_cancel, ← hu, add_sub_cancel_right]
  refine (hinj.tsum_eq hs).symm.trans (tsum_congr fun j => ?_)
  unfold f loc
  apply ite_eq_left
  constructor
  · rw [crt_iff hg hgh hvc hr, add_sub_cancel_left]
    exact dvd_mul_right _ _
  rw [sub_add_cancel]
  exact dvd_mul_right _ _

private theorem shifted_actual (w : 𝓢(ℝ, ℂ)) {X g c d b : ℕ} {h r : ℤ}
    (hX : 1 ≤ X) (hg : 1 ≤ g) (hc : 1 ≤ c) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hgh : (g:ℤ) ∣ h) (hdc : d.Coprime c) (hbc : b.Coprime c)
    (hr : (↑(d*b:ℕ):ZMod c) * r = ((h / g:ℤ) : ZMod c)) :
    actual w X h (g*c) (g*(d*b)) =
      ∑' j : ℤ, w (((r:ℝ)/c - (h:ℝ)/X * scale X g c d b + j) / scale X g c d b) := by
  unfold actual
  rw [reindex (fun n => w ((n:ℝ) / X)) hg hc (Nat.mul_pos hd hb) hgh (hdc.mul_left hbc) hr]
  refine tsum_congr fun j => ?_
  congr 1
  unfold scale
  push_cast
  field_simp
  ring

private theorem density_scale {X g c d b : ℕ} {h : ℤ}
    (hg : 1 ≤ g) (hgh : (g:ℤ) ∣ h) (hdc : d.Coprime c) (hbc : b.Coprime c) :
    (X:ℂ) * (density h (g*c) (g*(d*b)) : ℂ) = (scale X g c d b : ℂ) := by
  rw [density, Nat.gcd_mul_left, (hdc.mul_left hbc).symm.gcd_eq_one, mul_one,
    ite_eq_left hgh, scale]
  push_cast
  have hg' : (g:ℂ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  rw [show (g:ℂ)*c*(g*(d*b)) = g*(g*c*d*b) by ring,
    div_mul_eq_div_div, div_self hg', mul_one_div]

private theorem wave_angle {c d b : ℕ} [NeZero c] {a r : ℤ}
    (hr : (r:ZMod c) = (a:ZMod c) * (d:ZMod c)⁻¹ * (b:ZMod c)⁻¹) (k : ℕ) :
    wave a c d k b = Geom.expo ((k:ℝ)*r/c) := by
  have he : (a:ZMod c) * k * (d:ZMod c)⁻¹ * (b:ZMod c)⁻¹ =
      ((k*r:ℤ) : ZMod c) := by
    rw [Int.cast_mul, Int.cast_natCast, hr]
    ring
  rw [wave, dite_eq_right (NeZero.ne c), Dwork.Tau.phase, he, ZMod.stdAddChar_coe, Geom.expo]
  congr 1
  push_cast
  ring

private theorem both_angle (w : 𝓢(ℝ, ℂ)) {c d b : ℕ} [NeZero c] {a r : ℤ}
    (hr : (r:ZMod c) = (a:ZMod c) * (d:ZMod c)⁻¹ * (b:ZMod c)⁻¹)
    (u z : ℝ) (k : ℕ) :
    both w u z a c d b k =
      (𝓕 w) (k * z) * Geom.expo (k * ((r:ℝ)/c - u*z)) +
      (𝓕 w) (-(k * z)) * Geom.expo (-(k * ((r:ℝ)/c - u*z))) := by
  have hr' : ((-r:ℤ):ZMod c) = ((-a:ℤ):ZMod c) * (d:ZMod c)⁻¹ * (b:ZMod c)⁻¹ := by
    rw [Int.cast_neg, Int.cast_neg, hr, neg_mul, neg_mul]
  rw [both, amp, amp, wave_angle hr k, wave_angle hr' k, Int.cast_neg,
    mul_assoc, mul_assoc, ← Geom.expo_add, ← Geom.expo_add]
  congr 3 <;> ring

/-- The simultaneous congruences with displacement h reduce to one
translated lattice with positive and negative Fourier modes. -/
theorem progression (w : 𝓢(ℝ, ℂ)) {X g c d b : ℕ} {h : ℤ}
    (hX : 1 ≤ X) (hg : 1 ≤ g) (hc : 1 ≤ c) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hgh : (g:ℤ) ∣ h) (hdc : d.Coprime c) (hbc : b.Coprime c) :
    HasSum (fun k : ℕ => if k = 0 then (0:ℂ) else
      (scale X g c d b:ℂ) * both w ((h:ℝ)/X) (scale X g c d b) (h/g) c d b k)
      (err w X h (g*c) (g*(d*b))) := by
  let _ : NeZero c := ⟨by omega⟩
  obtain ⟨r, hr, he⟩ := crt_residue (h/g) hdc hbc
  have hz : 0 < scale X g c d b := by unfold scale; positivity
  rw [err, density_scale hg hgh hdc hbc, shifted_actual w hX hg hc hd hb hgh hdc hbc he]
  apply (poisson w hz ((r:ℝ)/c - (h:ℝ)/X * scale X g c d b)).congr_fun
  intro k
  rw [both_angle w hr]

end GBLin.ShiftSum

end

end

/- ShiftSumDecay -/
section

/-!
Lipschitz estimate and truncation of the two signed Poisson frequencies.
The unit modulus and exponential distance argument follow the geometric
phase estimates in FouvryIwaniec1992Tau3ApAverage18over34.GeomEShift.
-/

noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean
open scoped SchwartzMap FourierTransform
namespace GBLin.ShiftSum

private theorem phase_diff (x y : ℝ) :
    ‖Geom.expo x - Geom.expo y‖ ≤ 2 * Real.pi * |x-y| := by
  have he : Geom.expo (x-y) =
      Complex.exp (Complex.I * (↑(2 * Real.pi * (x-y)) : ℂ)) := by
    unfold Geom.expo
    push_cast
    ring_nf
  rw [show Geom.expo x - Geom.expo y =
      (Geom.expo (x-y) - 1) * Geom.expo y by
    rw [sub_mul, ← Geom.expo_add, sub_add_cancel, one_mul],
    norm_mul, Geom.norm_expo, mul_one, he]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)])

theorem amp_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1 →
      (∀ t, ‖amp w u t‖ ≤ C) ∧
      (∀ s t, ‖amp w u s - amp w u t‖ ≤ C * |s-t|) := by
  let F : 𝓢(ℝ, ℂ) := 𝓕 w
  let M := SchwartzMap.seminorm ℝ 0 0 F
  let D := SchwartzMap.seminorm ℝ 0 1 F
  have hM (x : ℝ) : ‖F x‖ ≤ M := SchwartzMap.norm_le_seminorm ℝ F x
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hD (x : ℝ) : ‖deriv F x‖ ≤ D := by
    simpa only [pow_zero, one_mul, iteratedDeriv_one] using
      SchwartzMap.le_seminorm' ℝ 0 1 F x
  refine ⟨max 1 (max M (D + M * (2 * Real.pi))), le_max_left _ _, ?_⟩
  intro u hu
  constructor
  · intro t
    rw [amp, norm_mul, Geom.norm_expo, mul_one]
    exact (hM t).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro s t
  have hf : ‖F s - F t‖ ≤ D * |s-t| := by
    rw [← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => F.differentiable x) (fun x _ => hD x) (Set.mem_univ t) (Set.mem_univ s)
  have he : ‖Geom.expo (-u*s) - Geom.expo (-u*t)‖ ≤ 2 * Real.pi * |s-t| := by
    refine (phase_diff _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← mul_sub, abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) hu
  rw [show amp w u s - amp w u t = (F s - F t) * Geom.expo (-u*s) +
    F t * (Geom.expo (-u*s) - Geom.expo (-u*t)) by unfold amp F; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Geom.norm_expo, mul_one]
  refine (add_le_add hf (mul_le_mul (hM t) he (norm_nonneg _) hM0)).trans ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _)

private theorem power_control (m : ℕ) (hm : (0.000001 : ℝ) * m = 3)
    {X z k : ℝ} (hX : 0 < X) (hz : 0 < z) (hk : 0 < k)
    (hmin : 1 ≤ 8 * X * z) (hmax : X^(0.000001:ℝ) ≤ k * z) :
    X * k^2 ≤ 64 * (k*z)^(m+2) := by
  have hm' : X^3 ≤ (k*z)^m := by
    have hp := pow_le_pow_left₀ (by positivity) hmax m
    rw [← Real.rpow_mul_natCast hX.le, hm,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hp
    exact hp
  have hl : 1 ≤ (8*X*z)^2 := one_le_pow₀ hmin
  calc
    _ ≤ X * k^2 * (8*X*z)^2 := le_mul_of_one_le_right (by positivity) hl
    _ = 64 * (X^3 * (k*z)^2) := by ring
    _ ≤ _ := by
      rw [pow_add]
      gcongr

private theorem amp_tail (w : 𝓢(ℝ, ℂ)) (u : ℝ) (m : ℕ)
    {X z k t : ℝ} (hX : 0 < X) (hk : 0 < k)
    (hpow : X * k^2 ≤ 64 * (k*z)^(m+2)) (ht : ‖t‖ = k*z) :
    ‖amp w u t‖ ≤ 64 * SchwartzMap.seminorm ℝ (m+2) 0 (𝓕 w) / (X * k^2) := by
  rw [amp, norm_mul, Geom.norm_expo, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖(𝓕 w) t‖ * (64 * (k*z)^(m+2)) :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 64 * (‖t‖^(m+2) * ‖(𝓕 w) t‖) := by rw [ht]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ _ _ _) (by norm_num)

private theorem wave_bound (a : ℤ) (c d k b : ℕ) : ‖wave a c d k b‖ ≤ 1 := by
  unfold wave
  split <;> simp

private theorem point_tail (w : 𝓢(ℝ, ℂ)) (u : ℝ) (m : ℕ)
    (hm : (0.000001 : ℝ) * m = 3) {X z : ℝ} (a : ℤ) (c d b k : ℕ)
    (hX : 0 < X) (hz : 0 < z) (hk : 0 < k)
    (hmin : 1 ≤ 8 * X * z) (hmax : X^(0.000001:ℝ) ≤ k*z) :
    ‖(z:ℂ) * both w u z a c d b k‖ ≤
      (128 * SchwartzMap.seminorm ℝ (m+2) 0 (𝓕 w) * z / X) * (1 / (k:ℝ)^2) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hpow := power_control m hm hX hz hk' hmin hmax
  have ht : ‖(k:ℝ) * z‖ = (k:ℝ) * z := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hp := amp_tail w u m hX hk' hpow ht
  have hn := amp_tail w u m hX hk' hpow ((norm_neg _).trans ht)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, both]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hz.le).trans ?_
  rw [norm_mul, norm_mul]
  have hp' := (mul_le_of_le_one_right (norm_nonneg _) (wave_bound a c d k b)).trans hp
  have hn' := (mul_le_of_le_one_right (norm_nonneg _) (wave_bound (-a) c d k b)).trans hn
  refine (mul_le_mul_of_nonneg_left (add_le_add hp' hn') hz.le).trans_eq ?_
  field_simp
  ring

private theorem tail_general (w : 𝓢(ℝ, ℂ)) (m : ℕ)
    (hm : (0.000001 : ℝ) * m = 3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X H : ℕ} {z u : ℝ} {a : ℤ} {c d b : ℕ} {v : ℂ},
      1 ≤ X → 0 < z → 1 ≤ 8*(X:ℝ)*z →
      (X:ℝ)^(0.000001:ℝ) < ((H:ℝ)+1)*z →
      HasSum (fun k : ℕ => if k = 0 then (0:ℂ) else
        (z:ℂ) * both w u z a c d b k) v →
      ‖v - (z:ℂ) * (∑ k ∈ Icc 1 H, both w u z a c d b k)‖ ≤ C*z/X := by
  let A := SchwartzMap.seminorm ℝ (m+2) 0 (𝓕 w)
  let B := ∑' k : ℕ, 1 / (k:ℝ)^2
  have ha : 0 ≤ A :=
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 w) (m+2) 0)
  have hB : HasSum (fun k : ℕ => 1 / (k:ℝ)^2) B :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).hasSum
  refine ⟨max 1 (128 * A * B), le_max_left _ _, ?_⟩
  intro X H z u a c d b v hX hz hmin hmax hs
  have hX' : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  let f (k : ℕ) := if k ∈ Icc 1 H then (z:ℂ) * both w u z a c d b k else 0
  have hs' : HasSum f ((z:ℂ) * (∑ k ∈ Icc 1 H, both w u z a c d b k)) := by
    rw [mul_sum, ← sum_congr (s₁ := Icc 1 H) (f := f) rfl
      (fun k hk => show f k = (z:ℂ) * both w u z a c d b k from ite_eq_left hk)]
    exact hasSum_sum_of_ne_finset_zero fun _ h => ite_eq_right h
  refine le_trans ((hs.sub hs').norm_le_of_bounded
    (hB.mul_left (128 * A * z / X)) ?_) ?_
  swap
  · calc
      _ = 128 * A * B * z / X := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  intro k
  by_cases hk : k = 0
  · subst k
    simp [f]
  by_cases hle : k ≤ H
  · have hm' : k ∈ Icc 1 H := mem_Icc.mpr ⟨by omega, hle⟩
    rw [ite_eq_right hk, show f k = _ from ite_eq_left hm', sub_self, norm_zero]
    positivity
  have hn : k ∉ Icc 1 H := fun h => hle (mem_Icc.mp h).2
  rw [ite_eq_right hk, show f k = 0 from ite_eq_right hn, sub_zero]
  refine point_tail w u m hm a c d b k hX' hz (Nat.pos_of_ne_zero hk) hmin ?_
  exact hmax.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show H + 1 ≤ k by omega)) hz.le)

theorem tail_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X H : ℕ} {z u : ℝ} {a : ℤ} {c d b : ℕ} {v : ℂ},
      1 ≤ X → 0 < z → 1 ≤ 8*(X:ℝ)*z →
      (X:ℝ)^(0.000001:ℝ) < ((H:ℝ)+1)*z →
      HasSum (fun k : ℕ => if k = 0 then (0:ℂ) else
        (z:ℂ) * both w u z a c d b k) v →
      ‖v - (z:ℂ) * (∑ k ∈ Icc 1 H, both w u z a c d b k)‖ ≤ C*z/X :=
  tail_general w 3000000 (by norm_num)

end GBLin.ShiftSum

end

end

/- ShiftSumTrunc -/
section

/-! The dual cutoff is rounded down. In a small box it can be zero, in
which case the tail estimate deals with the entire sum. -/

noncomputable section
open Finset Dwork.Tau Dwork.Tau.Mean
open scoped SchwartzMap FourierTransform
namespace GBLin.ShiftSum

def truncation (X g Q V U : ℕ) : ℕ :=
  ⌊(X:ℝ)^(0.000001:ℝ) * Q * V * U * g / X⌋₊

theorem truncation_le {X g Q V U : ℕ} (hX : 1 ≤ X) :
    (truncation X g Q V U : ℝ)*X ≤ (X:ℝ)^(0.000001:ℝ) * Q * V * U * g :=
  (le_div_iff₀ (by positivity : 0 < (X:ℝ))).mp (Nat.floor_le (by positivity))

theorem volume_bound {X g Q V U : ℕ} (hX : 1 ≤ X)
    (hq : (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ))
    (hu : (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ)) (hg : 1 ≤ g) :
    (g:ℝ)*Q*V*U ≤ 8*(X:ℝ)^2 := by
  have hxp : (X:ℝ)^(0.5714:ℝ) ≤ X :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast hX) (by norm_num)
  calc
    _ = (Q:ℝ)*g * (U*V*1) := by ring
    _ ≤ (Q:ℝ)*g * (U*V*g) := by gcongr; exact_mod_cast hg
    _ ≤ (2*(X:ℝ)^(0.5714:ℝ)) * (4*(X:ℝ)^(0.5714:ℝ)) := by gcongr
    _ ≤ (2*(X:ℝ))*(4*X) := by gcongr
    _ = _ := by ring

private theorem scale_region {X Q V U g c d b : ℕ}
    (hX : 1 ≤ X) (hg : 1 ≤ g)
    (hvol : (g:ℝ)*Q*V*U ≤ 8*(X:ℝ)^2)
    (hc : c ∈ Ioc (Q/2) Q) (hd : d ∈ Recip.units c (V/2) V)
    (hb : b ∈ Recip.units c (U/2) U) :
    0 < scale X g c d b ∧ 1 ≤ 8*(X:ℝ)*scale X g c d b ∧
    (X:ℝ)^(0.000001:ℝ) < ((truncation X g Q V U:ℝ)+1)*scale X g c d b ∧
    scale X g c d b / X ≤ 8 / (Q*V*U:ℝ) := by
  obtain ⟨hc₁,hc₂⟩ := mem_Ioc.mp hc
  obtain ⟨⟨hd₁,hd₂⟩,_⟩ := Recip.mem_units.mp hd
  obtain ⟨⟨hb₁,hb₂⟩,_⟩ := Recip.mem_units.mp hb
  have cp : 0 < c := by omega
  have dp : 0 < d := by omega
  have bp : 0 < b := by omega
  have qp : 0 < Q := by omega
  have vp : 0 < V := by omega
  have up : 0 < U := by omega
  have ha : (g:ℝ)*c*d*b ≤ (g:ℝ)*Q*V*U := by gcongr
  unfold scale
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    convert ha.trans hvol using 1
    ring
  · rw [← mul_div_assoc, lt_div_iff₀ (by positivity), ← div_lt_iff₀ (by positivity)]
    have hlt : (X:ℝ)^(0.000001:ℝ) * Q * V * U * g / X <
        (truncation X g Q V U:ℝ) + 1 := Nat.lt_floor_add_one _
    refine lt_of_le_of_lt ?_ hlt
    calc
      _ ≤ (X:ℝ)^(0.000001:ℝ) * (g*Q*V*U) / X := by gcongr
      _ = _ := by ring
  · have h1 : (Q:ℝ) ≤ 2*c := by exact_mod_cast (show Q ≤ 2*c by omega)
    have h2 : (V:ℝ) ≤ 2*d := by exact_mod_cast (show V ≤ 2*d by omega)
    have h3 : (U:ℝ) ≤ 2*b := by exact_mod_cast (show U ≤ 2*b by omega)
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (X:ℝ) * ((2*c)*(2*d)*(2*b)) := by gcongr
      _ = 8 * ((1:ℝ)*c*d*b*X) := by ring
      _ ≤ _ := by gcongr; exact_mod_cast hg

private theorem shell_small {Q V U : ℕ} (hQ : 1 ≤ Q) (hV : 1 ≤ V) (hU : 1 ≤ U)
    (α β γ : ℕ → ℂ) (hα : ∀ c, ‖α c‖ ≤ 1) (hβ : ∀ d, ‖β d‖ ≤ 1)
    (hγ : ∀ b, ‖γ b‖ ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (P : ℕ → ℕ → ℕ → ℂ)
    (hP : ∀ c ∈ Ioc (Q/2) Q, ∀ d ∈ Recip.units c (V/2) V,
      ∀ b ∈ Recip.units c (U/2) U, ‖P c d b‖ ≤ C/(Q*V*U:ℝ)) :
    ‖shell Q V U α β γ P‖ ≤ C := by
  unfold shell
  have hcount (c : ℕ) (hc : c ∈ Ioc (Q/2) Q) (d : ℕ) (hd : d ∈ Recip.units c (V/2) V) :
      ‖∑ b ∈ Recip.units c (U/2) U, α c * β d * γ b * P c d b‖ ≤
        U * (C/(Q*V*U:ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Recip.units c (U/2) U, C/(Q*V*U:ℝ) := by
        refine sum_le_sum fun b hb => ?_
        rw [norm_mul, norm_mul, norm_mul]
        apply le_trans _ (hP c hc d hd b hb)
        apply mul_le_of_le_one_left (norm_nonneg _)
        calc
          _ ≤ (1:ℝ)*1*1 := by gcongr; exact hα _; exact hβ _; exact hγ _
          _ = _ := by norm_num
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact Recip.units_card_le _ _ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ c ∈ Ioc (Q/2) Q, ∑ _ ∈ Recip.units c (V/2) V,
        U * (C/(Q*V*U:ℝ)) := sum_le_sum fun c hc =>
      (norm_sum_le _ _).trans (sum_le_sum (hcount c hc))
    _ ≤ (Q*V:ℝ) * (U * (C/(Q*V*U:ℝ))) := by
      simp only [sum_const, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum]
      gcongr
      exact_mod_cast card_outer Q V
    _ = _ := by field_simp

theorem block_compare (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X g Q V U : ℕ} {h : ℤ},
      1 ≤ X → 1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U →
      (g:ℤ) ∣ h → (g:ℝ)*Q*V*U ≤ 8*(X:ℝ)^2 →
      ∀ α β γ : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      let H := truncation X g Q V U
      let F := amp w ((h:ℝ)/X)
      ‖block (err w X h) g Q V U α β γ -
        shell Q V U α β γ (tone (h/g) X g H F) -
        shell Q V U α β γ (tone (-(h/g)) X g H (fun t => F (-t)))‖ ≤ 8*C := by
  obtain ⟨C,hC,ht⟩ := tail_bound w
  refine ⟨C,hC,?_⟩
  intro X g Q V U h hX hg hQ hV hU hgh hv α β γ hα hβ hγ H F
  let P (c d b : ℕ) := err w X h (g*c) (g*(d*b)) -
    tone (h/g) X g H F c d b - tone (-(h/g)) X g H (fun t => F (-t)) c d b
  have hCP : 0 ≤ 8*C := by linarith
  have hP : ∀ c ∈ Ioc (Q/2) Q, ∀ d ∈ Recip.units c (V/2) V,
      ∀ b ∈ Recip.units c (U/2) U, ‖P c d b‖ ≤ 8*C/(Q*V*U:ℝ) := by
    intro c hc d hd b hb
    obtain ⟨hz,h1,h2,h3⟩ := scale_region hX hg hv hc hd hb
    have cp : 1 ≤ c := (Nat.zero_le _).trans_lt (mem_Ioc.mp hc).1
    have dp : 1 ≤ d := (Nat.zero_le _).trans_lt (Recip.mem_units.mp hd).1.1
    have bp : 1 ≤ b := (Nat.zero_le _).trans_lt (Recip.mem_units.mp hb).1.1
    have hh := ht hX hz h1 h2 (progression w hX hg cp dp bp hgh
      (Recip.mem_units.mp hd).2 (Recip.mem_units.mp hb).2)
    simp only [both, sum_add_distrib, mul_add, sub_add_eq_sub_sub] at hh
    change ‖P c d b‖ ≤ _ at hh
    calc
      _ ≤ C * scale X g c d b / X := hh
      _ = C * (scale X g c d b / X) := mul_div_assoc _ _ _
      _ ≤ C * (8/(Q*V*U:ℝ)) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = _ := by ring
  have ht' := shell_small hQ hV hU α β γ hα hβ hγ hCP P hP
  simpa only [block,shell,P,mul_sub,sum_sub_distrib] using ht'

end GBLin.ShiftSum

end

end

/- ShiftSumBox -/
section

/-! A power saving for a single rectangular box. The common divisor is
kept in the dual cutoff, so the estimate is uniform up to the full range
of the displacement in SplitGeo.energy_bound. -/

noncomputable section
open Filter Finset Dwork.Tau Dwork.Tau.Mean
open scoped SchwartzMap
namespace GBLin.ShiftSum

private theorem lines_large :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {Q V U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) →
      (V:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
      a ≠ 0 → (a.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      LinesBound a Q V (truncation X g Q V U) U
        (C * (X:ℝ)^(-(0.000015:ℝ)) * Q * V * U) := by
  obtain ⟨C,hC,hc⟩ := GBLin.SplitGeo.energy_bound
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with X h hX
  intro Q V U g a hQ hV hU hg hUV hq hv hu ha ha'
  let H := truncation X g Q V U
  have hx : (0:ℝ) < X := by positivity
  refine lines_of_energy (by positivity) ?_
  intro f hf
  by_cases hh : 1 ≤ H
  · have hsize : (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g := by
      calc
        _ ≤ (X:ℝ)^(0.000001:ℝ)*Q*V*U*g := truncation_le hX
        _ ≤ 2*((X:ℝ)^(0.000001:ℝ)*Q*V*U*g) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    rw [mul_pow, Real.sq_sqrt hC.le, sq ((X:ℝ)^(-(0.000015:ℝ))), ← Real.rpow_add hx,
      show -(0.000015:ℝ) + -0.000015 = -0.00003 by norm_num]
    exact h hQ hV hh hU hg hUV hq hv hu hsize ha ha' f hf
  · have hz : truncation X g Q V U = 0 := Nat.eq_zero_of_not_pos hh
    simp only [hz, energy, show Icc 1 0 = (∅:Finset ℕ) from by simp, sum_empty,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity

private theorem quotient_shift {X g : ℕ} {h : ℤ}
    (hg : 1 ≤ g) (hh : h ≠ 0) (hv : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ))
    (hgh : (g:ℤ) ∣ h) :
    h/g ≠ 0 ∧ ((h/g).natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) := by
  have he := Int.mul_ediv_cancel' hgh
  have he' : h.natAbs = g * (h/g).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs he.symm
  refine ⟨fun hz => hh (by rw [← he, hz, mul_zero]), ?_⟩
  refine le_trans ?_ hv
  exact_mod_cast (show (h/g).natAbs ≤ h.natAbs by rw [he']; exact Nat.le_mul_of_pos_left _ hg)

private theorem combine_real {X C D K : ℝ} (hX : 1 ≤ X) (hD : 1 ≤ D) :
    8*D + 264*C*X^(0.000001:ℝ)*(K*X^(-(0.000015:ℝ)))*X +
      264*C*X^(0.000001:ℝ)*(K*X^(-(0.000015:ℝ)))*X ≤
      (8*D + 528*C*K)*X^(0.999986:ℝ) := by
  have hp : 0 < X := by linarith
  have he : X^(0.000001:ℝ)*X^(-(0.000015:ℝ))*X = X^(0.999986:ℝ) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add_one hp.ne',
      show (0.000001:ℝ) + -0.000015 + 1 = 0.999986 by norm_num]
  have hh : 8*D ≤ 8*D*X^(0.999986:ℝ) := le_mul_of_one_le_right
    (by linarith) (Real.one_le_rpow hX (by norm_num))
  calc
    _ = 8*D + (528*C*K)*(X^(0.000001:ℝ)*X^(-(0.000015:ℝ))*X) := by ring
    _ ≤ _ := by rw [he, add_mul]; exact add_le_add_left hh _

private theorem triangle {x y z : ℂ} :
    ‖x‖ ≤ ‖x-y-z‖ + ‖y‖ + ‖z‖ := by
  calc
    _ = ‖(x-y-z)+y+z‖ := by congr 1; abel
    _ ≤ ‖(x-y-z)+y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left (norm_add_le _ _) _

private theorem ordered_box (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {g Q V U : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) → (g:ℤ) ∣ h →
      1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) →
      (V:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
      Blocked (err w X h) g Q V U (C * (X:ℝ)^(0.999986:ℝ)) := by
  obtain ⟨C,hC,hamp⟩ := amp_bound w
  obtain ⟨D,hD,herr⟩ := block_compare w
  obtain ⟨K,hK,hk⟩ := lines_large
  have hc : 0 < C := by linarith
  have hd : 0 < D := by linarith
  refine ⟨8*D + 528*C*K, by positivity, ?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hlin hX
  intro h g Q V U hh hhs hgh hg hQ hV hU hUV hq hv hu α β γ hα hβ hγ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hs : |(h:ℝ)/X| ≤ 1 := by
    rw [abs_div,Nat.abs_cast,div_le_one (by positivity)]
    have he : |(h:ℝ)| = (h.natAbs:ℝ) := by
      rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
    exact he.le.trans (hhs.trans (Real.rpow_le_self_of_one_le hx (by norm_num)))
  obtain ⟨ha,han⟩ := quotient_shift hg hh hhs hgh
  have ep := hlin hQ hV hU hg hUV hq hv hu ha han
  have em := hlin hQ hV hU hg hUV hq hv hu (neg_ne_zero.mpr ha)
    (by simpa only [Int.natAbs_neg] using han)
  have ht : 1 ≤ (X:ℝ)^(0.000001:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hH := truncation_le (Q := Q) (V := V) (U := U) (g := g) hX
  obtain ⟨hf,hl⟩ := hamp _ hs
  have hpos := shell_tone_bound hg hQ hV hU ht hH (by positivity) ep
    α β γ hα hβ hγ hC _ hf hl
  have hneg := shell_tone_bound hg hQ hV hU ht hH (by positivity) em
    α β γ hα hβ hγ hC (fun t => amp w ((h:ℝ)/X) (-t)) (fun _ => hf _)
    (fun s t => by simpa only [neg_sub_neg, abs_sub_comm t s] using hl (-s) (-t))
  have hc' := herr hX hg hQ hV hU hgh (volume_bound hX hq hu hg) α β γ hα hβ hγ
  exact (triangle.trans (add_le_add (add_le_add hc' hpos) hneg)).trans (combine_real hx hD)

private theorem swap_box {F : ℕ → ℕ → ℂ} {g Q V U : ℕ} {Y : ℝ}
    (h : Blocked F g Q U V Y) : Blocked F g Q V U Y := by
  intro α β γ hα hβ hγ
  refine le_trans (le_of_eq ?_) (h α γ β hα hγ hβ)
  congr 1
  unfold block
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rw [mul_comm d b]
  ring

theorem boxed (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {g Q V U : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) → (g:ℤ) ∣ h →
      1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) →
      (V:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
      (U:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
      Blocked (err w X h) g Q V U (C * (X:ℝ)^(0.999986:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := ordered_box w
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with X hi
  intro h g Q V U hh hhs hgh hg hQ hV hU hq hv hu huv
  rcases le_total U V with h|h
  · exact hi hh hhs hgh hg hQ hV hU h hq hv huv
  · exact swap_box (hi hh hhs hgh hg hQ hU hV h hq hu (by rw [mul_comm (V:ℝ)]; exact huv))

end GBLin.ShiftSum

end

end

/- ShiftSumGcd -/
section

/-! Split the common divisor of q and a*l between a and l by taking
t = gcd(g,a) first.  The resulting extra condition (d,g/t) = 1 depends
only on the middle variable, so can be absorbed into its coefficient. -/
noncomputable section
open Finset Dwork.Tau
namespace GBLin.ShiftSum

private def grid (L R S : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 L ×ˢ (Icc 1 R ×ˢ Icc 1 S)

private def entries (L R g t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((grid L R R).filter fun x => x.1.gcd (x.2.1*x.2.2) = g).filter fun x => g.gcd x.2.1 = t

private def reduced (L R g t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (grid (L/g) (R/t) (R/(g/t))).filter (fun x =>
    x.2.1.Coprime x.1 ∧ x.2.2.Coprime x.1 ∧ x.2.1.Coprime (g/t))

private def rebuild (g t : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (g*x.1,t*x.2.1,(g/t)*x.2.2)

private theorem mem_entries {q a l L R g t : ℕ} :
    (q,a,l) ∈ entries L R g t ↔
      ((1 ≤ q ∧ q ≤ L) ∧ (1 ≤ a ∧ a ≤ R) ∧ (1 ≤ l ∧ l ≤ R)) ∧
      q.gcd (a*l) = g ∧ g.gcd a = t := by
  simp only [entries, grid, mem_filter, mem_product, mem_Icc, and_assoc]

private theorem mem_reduced {c d b L R g t : ℕ} :
    (c,d,b) ∈ reduced L R g t ↔
      ((1 ≤ c ∧ c ≤ L/g) ∧ (1 ≤ d ∧ d ≤ R/t) ∧ (1 ≤ b ∧ b ≤ R/(g/t))) ∧
      d.Coprime c ∧ b.Coprime c ∧ d.Coprime (g/t) := by
  simp only [reduced, grid, mem_filter, mem_product, mem_Icc]

private theorem scaled_range (k m N : ℕ) (hk : 0 < k) :
    (1 ≤ k*m ∧ k*m ≤ N) ↔ (1 ≤ m ∧ m ≤ N/k) := by
  rw [Nat.le_div_iff_mul_le hk, mul_comm m k]
  exact and_congr (show 0 < k*m ↔ 0 < m from
    ⟨fun he => Nat.pos_of_mul_pos_left he, fun he => Nat.mul_pos hk he⟩) Iff.rfl

private theorem factor_one {k : ℕ} (hk : 0 < k) (m : ℕ) :
    k*m = k ↔ m = 1 := by
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hk (h.trans (Nat.mul_one k).symm),
    fun h => by rw [h,mul_one]⟩

private theorem rebuild_product {g t : ℕ} (ht : t ∣ g) (d b : ℕ) :
    t*d*((g/t)*b) = g*(d*b) := by
  calc
    _ = (t*(g/t))*(d*b) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' ht]

private theorem rebuild_mem {L R g t : ℕ} (hg : 0 < g) (ht : t ∈ g.divisors)
    (c d b : ℕ) : rebuild g t (c,d,b) ∈ entries L R g t ↔ (c,d,b) ∈ reduced L R g t := by
  have ht0 := Nat.pos_of_mem_divisors ht
  have ht1 := Nat.dvd_of_mem_divisors ht
  have hs0 : 0 < g/t := Nat.div_pos (Nat.le_of_dvd hg ht1) ht0
  have hgc : Nat.gcd (g*c) (t*d*((g/t)*b)) = g ↔ d.Coprime c ∧ b.Coprime c := by
    rw [rebuild_product ht1, Nat.gcd_mul_left, factor_one hg, Nat.gcd_comm]
    exact Nat.coprime_mul_iff_left
  have hgt : Nat.gcd g (t*d) = t ↔ d.Coprime (g/t) := by
    have he : (t*d).gcd g = t * d.gcd (g/t) := by
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' ht1]
    rw [Nat.gcd_comm, he, factor_one ht0]
  change (g*c,t*d,(g/t)*b) ∈ entries L R g t ↔ _
  rw [mem_entries, mem_reduced, scaled_range g c L hg, scaled_range t d R ht0,
    scaled_range (g/t) b R hs0, hgc, hgt]
  exact and_congr Iff.rfl and_assoc

private theorem rebuild_inj {g t : ℕ} (hg : 0 < g) (ht : t ∈ g.divisors) :
    Function.Injective (rebuild g t) := by
  have ht0 := Nat.pos_of_mem_divisors ht
  have hs0 : 0 < g/t := Nat.div_pos (Nat.le_of_dvd hg (Nat.dvd_of_mem_divisors ht)) ht0
  rintro ⟨c,d,b⟩ ⟨c',d',b'⟩ he
  simp only [rebuild, Prod.mk.injEq] at he ⊢
  exact ⟨Nat.eq_of_mul_eq_mul_left hg he.1, Nat.eq_of_mul_eq_mul_left ht0 he.2.1,
    Nat.eq_of_mul_eq_mul_left hs0 he.2.2⟩

private theorem rebuild_surj {L R g t : ℕ} (hg : 0 < g) (ht : t ∈ g.divisors)
    (x : ℕ × ℕ × ℕ) (hx : x ∈ entries L R g t) :
    ∃ y, ∃ _ : y ∈ reduced L R g t, rebuild g t y = x := by
  rcases x with ⟨q,a,l⟩
  obtain ⟨_, hga, hgt⟩ := mem_entries.mp hx
  have hgq : g ∣ q := hga ▸ Nat.gcd_dvd_left q (a*l)
  have hgal : g ∣ a*l := hga ▸ Nat.gcd_dvd_right q (a*l)
  have hta : t ∣ a := hgt ▸ Nat.gcd_dvd_right g a
  have htg := Nat.dvd_of_mem_divisors ht
  have hco : (g/t).Coprime (a/t) := by
    simpa only [hgt] using Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left a hg)
  have hsl : g/t ∣ l := by
    apply hco.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_mem_divisors ht)
    rw [Nat.mul_div_cancel' htg, ← mul_assoc, Nat.mul_div_cancel' hta]
    exact hgal
  have he : rebuild g t (q/g,a/t,l/(g/t)) = (q,a,l) := by
    simp only [rebuild,Nat.mul_div_cancel' hgq,Nat.mul_div_cancel' hta,Nat.mul_div_cancel' hsl]
  refine ⟨_, (rebuild_mem hg ht _ _ _).mp ?_, he⟩
  rwa [he]

private theorem rebuild_sum {L R g t : ℕ} (hg : 0 < g) (ht : t ∈ g.divisors)
    (f : ℕ × ℕ × ℕ → ℂ) :
    ∑ x ∈ entries L R g t, f x = ∑ y ∈ reduced L R g t, f (rebuild g t y) := by
  symm
  exact sum_bij (fun y _ => rebuild g t y)
    (fun ⟨c,d,b⟩ hy => (rebuild_mem hg ht c d b).mpr hy)
    (fun _ _ _ _ he => rebuild_inj hg ht he) (rebuild_surj hg ht) (fun _ _ => rfl)

private def rawTerm (F : ℕ → ℕ → ℂ) (α β γ : ℕ → ℂ) (x : ℕ × ℕ × ℕ) : ℂ :=
  α x.1 * β x.2.1 * γ x.2.2 * F x.1 (x.2.1 * x.2.2)

private theorem units_zero (m n : ℕ) :
    Recip.units m 0 n = (Icc 1 n).filter (fun i => i.Coprime m) := by
  ext i
  simp only [Recip.units, mem_filter, mem_Icc, mem_Ioc]
  rfl

private theorem rebuild_cut {L R g t : ℕ} (hg : 0 < g) (ht : t ∈ g.divisors)
    (F : ℕ → ℕ → ℂ) (α β γ : ℕ → ℂ) :
    ∑ x ∈ entries L R g t, rawTerm F α β γ x =
      cut F g (L/g) (R/t) (R/(g/t)) (fun c => α (g*c))
        (fun d => if d.Coprime (g/t) then β (t*d) else 0) (fun b => γ ((g/t)*b)) := by
  rw [rebuild_sum hg ht, reduced, sum_filter]
  simp only [grid, sum_product, rebuild, cut, units_zero, sum_filter, rawTerm,
    rebuild_product (Nat.dvd_of_mem_divisors ht)]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  by_cases hd : d.Coprime c
  · rw [ite_eq_left hd]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b.Coprime c
    · rw [ite_eq_left hb]
      by_cases hs : d.Coprime (g/t)
      · rw [ite_eq_left hs, ite_eq_left (And.intro hd (And.intro hb hs))]
      · rw [ite_eq_right hs, ite_eq_right (fun he => hs he.2.2), mul_zero, zero_mul, zero_mul]
    · rw [ite_eq_right hb, ite_eq_right (fun he => hb he.2.1)]
  · simp [hd]

private theorem partition_sum {ι : Type} (s : Finset ι) (r : Finset ℕ)
    (g : ι → ℕ) (f : ι → ℂ) (hs : ∀ x ∈ s, g x ∉ r → f x = 0) :
    ∑ x ∈ s, f x = ∑ i ∈ r, ∑ x ∈ s.filter (fun x => g x = i), f x := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_ite_eq]
  split
  · rfl
  · exact hs x hx ‹_›

private theorem total_split {F : ℕ → ℕ → ℂ} {h : ℤ} (hh : h ≠ 0)
    (hz : ∀ q v : ℕ, 1 ≤ q → 1 ≤ v → ¬ (q.gcd v : ℤ) ∣ h → F q v = 0)
    (L R : ℕ) (α β γ : ℕ → ℂ) :
    total F L R α β γ = ∑ g ∈ h.natAbs.divisors, ∑ t ∈ g.divisors,
      ∑ x ∈ entries L R g t, rawTerm F α β γ x := by
  have he : total F L R α β γ = ∑ x ∈ grid L R R, rawTerm F α β γ x := by
    simp only [grid, total, sum_product, rawTerm]
  rw [he]
  refine (partition_sum _ h.natAbs.divisors (fun x => x.1.gcd (x.2.1*x.2.2)) _ ?_).trans ?_
  · rintro ⟨q,a,l⟩ hx hbad
    simp only [grid,mem_product,mem_Icc] at hx
    have hnd : ¬ (q.gcd (a*l) : ℤ) ∣ h := by
      intro hd
      exact hbad (Nat.mem_divisors.mpr
        ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hd, Int.natAbs_ne_zero.mpr hh⟩)
    simp only [rawTerm, hz q (a*l) hx.1.1 (Nat.mul_pos hx.2.1.1 hx.2.2.1) hnd, mul_zero]
  · refine sum_congr rfl fun g hg => ?_
    exact partition_sum _ g.divisors (fun x : ℕ × ℕ × ℕ => g.gcd x.2.1) _ fun x _ hbad =>
      False.elim (hbad (Nat.mem_divisors.mpr
        ⟨Nat.gcd_dvd_left _ _, (Nat.pos_of_mem_divisors hg).ne'⟩))

theorem gcd_cut {F : ℕ → ℕ → ℂ} {h : ℤ} {L R : ℕ} {Y : ℝ}
    (hh : h ≠ 0) (hy : 0 ≤ Y)
    (hz : ∀ q v : ℕ, 1 ≤ q → 1 ≤ v → ¬ (q.gcd v : ℤ) ∣ h → F q v = 0)
    (hb : ∀ g ∈ h.natAbs.divisors, ∀ t ∈ g.divisors,
      CutBound F g (L/g) (R/t) (R/(g/t)) Y) :
    TotalBound F L R ((h.natAbs.divisors.card:ℝ)^2 * Y) := by
  intro α β γ hα hβ hγ
  rw [total_split hh hz]
  have hsub (g : ℕ) (hg : g ∈ h.natAbs.divisors) :
      ‖∑ t ∈ g.divisors, ∑ x ∈ entries L R g t, rawTerm F α β γ x‖ ≤
        (h.natAbs.divisors.card:ℝ) * Y := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ g.divisors, Y := by
        refine sum_le_sum fun t ht => ?_
        rw [rebuild_cut (Nat.pos_of_mem_divisors hg) ht]
        apply hb g hg t ht
        · exact fun _ => hα _
        · intro d
          split
          · exact hβ _
          · simp
        · exact fun _ => hγ _
      _ = (g.divisors.card:ℝ)*Y := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr hh)
          (Nat.dvd_of_mem_divisors hg)))) hy
  refine (norm_sum_le _ _).trans ((sum_le_sum hsub).trans ?_)
  rw [sum_const,nsmul_eq_mul,sq,mul_assoc]

end GBLin.ShiftSum

end

end

/- ShiftSumDyadic -/
section

/-! Split each positive summation interval into half-open dyadic blocks.
The three final blocks are padded by zero independently. -/

noncomputable section
open Finset Dwork.Tau.Recip

namespace GBLin.ShiftSum

private def pad (n : ℕ) (α : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j ≤ n then α j else 0

private theorem pad_le (n : ℕ) {α : ℕ → ℂ} (ha : ∀ j, ‖α j‖ ≤ 1)
    (j : ℕ) : ‖pad n α j‖ ≤ 1 := by
  unfold pad
  split
  · exact ha _
  · simp

private theorem split_Ioc (f : ℕ → ℂ) (n : ℕ) :
    (∑ x ∈ Ioc 0 (2^n), f x) =
      ∑ i ∈ range (n+1), ∑ x ∈ Ioc (2^i/2) (2^i), f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : 2^n ≤ (2:ℕ)^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have he : (2:ℕ)^(n+1)/2 = 2^n := by rw [pow_succ]; omega
    rw [sum_range_succ, ← ih, he, sum_Ioc_consecutive f (Nat.zero_le _) hle]

private theorem split_units (f : ℕ → ℂ) (c n : ℕ) :
    (∑ x ∈ units c 0 (2^n), f x) =
      ∑ i ∈ range (n+1), ∑ x ∈ units c (2^i/2) (2^i), f x := by
  simp only [units, sum_filter]
  exact split_Ioc _ n

private theorem split_cut (F : ℕ → ℕ → ℂ) (g l r s : ℕ) (α β γ : ℕ → ℂ) :
    cut F g (2^l) (2^r) (2^s) α β γ =
      ∑ i ∈ range (l+1), ∑ j ∈ range (r+1), ∑ k ∈ range (s+1),
        block F g (2^i) (2^j) (2^k) α β γ := by
  have e : Icc 1 (2^l) = Ioc (0:ℕ) (2^l) := by
    ext x
    rw [mem_Icc, mem_Ioc]
    omega
  unfold cut block
  rw [e, split_Ioc]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [split_units _ _ r]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [split_units _ _ s]
  rw [sum_comm (s := range (s+1))]
  exact sum_congr rfl fun c _ => sum_comm

private theorem pad_cut (F : ℕ → ℕ → ℂ) (g L R S l r s : ℕ) (α β γ : ℕ → ℂ)
    (hl : L ≤ l) (hr : R ≤ r) (hs : S ≤ s) :
    cut F g L R S α β γ =
      cut F g l r s (pad L α) (pad R β) (pad S γ) := by
  unfold cut
  have hl' : Icc 1 L ⊆ Icc 1 l := Icc_subset_Icc le_rfl hl
  have hu {q A B : ℕ} (h : A ≤ B) : units q 0 A ⊆ units q 0 B := by
    intro i hi
    rw [mem_units] at hi ⊢
    exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩
  refine Eq.trans ?_ (sum_subset hl' ?_)
  · refine sum_congr rfl fun c hc => ?_
    refine Eq.trans ?_ (sum_subset (hu (q := c) hr) ?_)
    · refine sum_congr rfl fun d hd => ?_
      refine Eq.trans ?_ (sum_subset (hu (q := c) hs) ?_)
      · refine sum_congr rfl fun b hb => ?_
        simp only [pad, ite_eq_left (mem_Icc.mp hc).2, ite_eq_left (mem_units.mp hd).1.2,
          ite_eq_left (mem_units.mp hb).1.2]
      · intro b hb hn
        have h : ¬ b ≤ S := fun he =>
          hn (mem_units.mpr ⟨⟨(mem_units.mp hb).1.1, he⟩, (mem_units.mp hb).2⟩)
        simp [pad, h]
    · intro d hd hn
      have h : ¬ d ≤ R := fun he =>
        hn (mem_units.mpr ⟨⟨(mem_units.mp hd).1.1, he⟩, (mem_units.mp hd).2⟩)
      simp [pad, h]
  · intro c hc hn
    have h : ¬ c ≤ L := fun he => hn (mem_Icc.mpr ⟨(mem_Icc.mp hc).1, he⟩)
    simp [pad, h]

private theorem block_endpoint {n i : ℕ} (hn : n ≠ 0)
    (hi : i ∈ range (Nat.log 2 n + 1 + 1)) : 2^i ≤ 2*n := by
  have h : i ≤ Nat.log 2 n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
    (by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn))

private theorem range_bound {n X : ℕ} (hn : n ≤ X) :
    ((range (Nat.log 2 n + 1 + 1)).card : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by
  rw [card_range]
  exact_mod_cast (show Nat.log 2 n + 1 + 1 ≤ Nat.log 2 X + 2 from
    Nat.add_le_add_right (Nat.log_mono_right hn) 2)

theorem dyadic_cut {F : ℕ → ℕ → ℂ} {g L R S X : ℕ} {Y : ℝ}
    (hL : L ≤ X) (hR : R ≤ X) (hS : S ≤ X) (hy : 0 ≤ Y)
    (hb : ∀ Q V U : ℕ, 1 ≤ Q → 1 ≤ V → 1 ≤ U →
      Q ≤ 2*L → V ≤ 2*R → U ≤ 2*S → Blocked F g Q V U Y) :
    CutBound F g L R S (((Nat.log 2 X:ℝ)+2)^3 * Y) := by
  intro α β γ ha hβ hγ
  have hzero : (0 : ℝ) ≤ ((Nat.log 2 X : ℝ) + 2)^3 * Y := by positivity
  by_cases hl : L = 0
  · simpa [cut, hl] using hzero
  by_cases hr : R = 0
  · simpa [cut, hr, units] using hzero
  by_cases hs : S = 0
  · simpa [cut, hs, units] using hzero
  rw [pad_cut F g L R S _ _ _ α β γ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) S).le, split_cut]
  let T (n : ℕ) := range (Nat.log 2 n + 1 + 1)
  calc
    _ ≤ ∑ _i ∈ T L, ∑ _j ∈ T R, ∑ _k ∈ T S, Y := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
      exact hb (2^i) (2^j) (2^k) (Nat.one_le_pow _ _ (by decide))
        (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
        (block_endpoint hl hi) (block_endpoint hr hj) (block_endpoint hs hk) _ _ _
        (pad_le L ha) (pad_le R hβ) (pad_le S hγ)
    _ = ((T L).card:ℝ) * (T R).card * (T S).card * Y := by
      simp only [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
      rw [pow_three']
      have hl' : ((T L).card : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := range_bound hL
      have hr' : ((T R).card : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := range_bound hR
      have hs' : ((T S).card : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := range_bound hS
      gcongr

end GBLin.ShiftSum

end

end

/- ShiftSumFree -/
section

/-! A common-divisor split followed by dyadic dissection. The divisor and
logarithmic losses use two millionths of the exponent each. -/
noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean
open scoped SchwartzMap FourierTransform
namespace GBLin.ShiftSum

theorem err_vanish (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (q v : ℕ)
    (hg : ¬ (q.gcd v : ℤ) ∣ h) : err w X h q v = 0 := by
  have hnone (n : ℤ) : ¬ ((q:ℤ) ∣ n ∧ (v:ℤ) ∣ n+h) := by
    rintro ⟨h₁,h₂⟩
    have hn : (q.gcd v : ℤ) ∣ n :=
      dvd_trans (by exact_mod_cast Nat.gcd_dvd_left q v) h₁
    have hnh : (q.gcd v : ℤ) ∣ n+h :=
      dvd_trans (by exact_mod_cast Nat.gcd_dvd_right q v) h₂
    exact hg (by simpa using dvd_sub hnh hn)
  simp [err, actual, hnone, density, hg]

private theorem small_nat {X n : ℕ} (hX : 1 ≤ X) {e : ℝ} (he : e ≤ 1)
    (h : (n:ℝ) ≤ (X:ℝ)^e) : n ≤ X := by
  have hh := h.trans (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ X by exact_mod_cast hX) he)
  rw [Real.rpow_one] at hh
  exact_mod_cast hh

private theorem div_band {u v n : ℕ} (hu : u ≤ 2*(n/v)) : u*v ≤ 2*n := by
  calc
    _ ≤ 2*(n/v)*v := Nat.mul_le_mul_right _ hu
    _ = 2*(v*(n/v)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le n v)

private theorem band_area {R U V t g X : ℕ} (ht : t ∣ g)
    (hu : U ≤ 2*(R/(g/t))) (hv : V ≤ 2*(R/t)) (hR : (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ)) :
    (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) := by
  have h : U*V*g ≤ 4*R^2 := by
    calc
      _ = U*V*(g/t*t) := by rw [Nat.div_mul_cancel ht]
      _ = U*(g/t)*(V*t) := by ring
      _ ≤ (2*R)*(2*R) := Nat.mul_le_mul (div_band hu) (div_band hv)
      _ = _ := by ring
  calc
    _ ≤ 4*(R:ℝ)^2 := by exact_mod_cast h
    _ ≤ 4*((X:ℝ)^(0.2857:ℝ))^2 := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (0.2857:ℝ)*((2:ℕ):ℝ) = 0.5714 by norm_num]

private theorem log_loss :
    ∀ᶠ X : ℕ in atTop, ((Nat.log 2 X : ℝ)+2)^3 ≤ 64 * (X:ℝ)^(0.000002:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.000002)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hl.eventually_ge_atTop 1,
    hh.eventually_lt_const zero_lt_one] with X hX hlog hlim
  simp only [Function.comp_apply, Real.rpow_natCast] at hlim
  have hu : Real.log X ^ 3 ≤ (X:ℝ)^(0.000002:ℝ) :=
    ((div_lt_one (by positivity)).mp hlim).le
  have hb : (2:ℝ)^Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hp := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hp
  have hn : (Nat.log 2 X:ℝ)+2 ≤ 4*Real.log X := by
    have hm := mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (Nat.log 2 X))
    change 1 ≤ Real.log X at hlog
    linarith only [hp,hm,hlog]
  calc
    _ ≤ (4*Real.log X)^3 := pow_le_pow_left₀ (by positivity) hn _
    _ = 64*Real.log X^3 := by ring
    _ ≤ _ := by gcongr

private theorem exponent_cost {X n : ℕ} {C D : ℝ} (hX : 1 ≤ X) (hC : 0 < C) (hD : 0 < D)
    (ht : (n:ℝ) ≤ D*(X:ℝ)^(0.000001:ℝ))
    (hl : ((Nat.log 2 X : ℝ)+2)^3 ≤ 64 * (X:ℝ)^(0.000002:ℝ)) :
    (n:ℝ)^2 * (((Nat.log 2 X : ℝ)+2)^3 * (C * (X:ℝ)^(0.999986:ℝ))) ≤
      D^2 * 64 * C * (X:ℝ)^(0.99999:ℝ) := by
  have hx : (0:ℝ) < X := by positivity
  calc
    _ ≤ (D*(X:ℝ)^(0.000001:ℝ))^2 * (64*(X:ℝ)^(0.000002:ℝ) * (C*(X:ℝ)^(0.999986:ℝ))) := by
      gcongr
    _ = D^2 * 64 * C * (((X:ℝ)^(0.000001:ℝ))^2 * (X:ℝ)^(0.000002:ℝ) *
      (X:ℝ)^(0.999986:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
        show (0.000001:ℝ)*((2:ℕ):ℝ)+0.000002+0.999986 = 0.99999 by norm_num]

theorem unrestricted_of_boxed
    (w : 𝓢(ℝ, ℂ))
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {g Q V U : ℕ},
          h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) → (g:ℤ) ∣ h →
          1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U →
          (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) →
          (V:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
          (U:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
          (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
          Blocked (err w X h) g Q V U (C * (X:ℝ)^(0.999986:ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      TotalBound (err w X h) L R (C * (X:ℝ)^(0.99999:ℝ)) := by
  obtain ⟨C,hC,hbox⟩ := h
  obtain ⟨D,hD,hd⟩ := InverseCompletion.farey_divisors_card_le_rpow 0.000001 (by norm_num)
  have hD0 : 0 < D := by linarith
  refine ⟨D^2*64*C, by positivity, ?_⟩
  filter_upwards [hbox,log_loss,eventually_ge_atTop 1] with X he hlog hX
  intro h L R hh hh' hL hR
  have hl := small_nat hX (by norm_num : (0.5714:ℝ) ≤ 1) hL
  have hr := small_nat hX (by norm_num : (0.2857:ℝ) ≤ 1) hR
  have hhx := small_nat hX (by norm_num : (0.281:ℝ) ≤ 1) hh'
  have hv : (h.natAbs.divisors.card:ℝ) ≤ D*(X:ℝ)^(0.000001:ℝ) := by
    refine (hd h.natAbs (Int.natAbs_pos.mpr hh)).trans ?_
    gcongr
  have hc := exponent_cost hX hC hD0 hv hlog
  intro α β γ hα hβ hγ
  refine le_trans ?_ hc
  refine gcd_cut (F := err w X h) (L := L) (R := R) hh (by positivity)
    (fun q v _ _ => err_vanish w X h q v) ?_ α β γ hα hβ hγ
  intro g hg t ht
  have hgh : (g:ℤ) ∣ h := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_divisors hg)
  refine dyadic_cut ((Nat.div_le_self ..).trans hl) ((Nat.div_le_self ..).trans hr)
    ((Nat.div_le_self ..).trans hr) (by positivity) ?_
  intro Q V U hQ hV hU hq hv hu
  refine he hh hh' hgh (Nat.pos_of_mem_divisors hg) hQ hV hU ?_ ?_ ?_
    (band_area (Nat.dvd_of_mem_divisors ht) hu hv hR)
  · exact (show (Q:ℝ)*g ≤ 2*(L:ℝ) by exact_mod_cast div_band hq).trans (by gcongr)
  · have hv' : (V:ℝ) ≤ 2*(R:ℝ) := by
      exact_mod_cast hv.trans (Nat.mul_le_mul_left 2 (Nat.div_le_self R _))
    exact hv'.trans (by gcongr)
  · have hu' : (U:ℝ) ≤ 2*(R:ℝ) := by
      exact_mod_cast hu.trans (Nat.mul_le_mul_left 2 (Nat.div_le_self R _))
    exact hu'.trans (by gcongr)

end GBLin.ShiftSum

end

end

/- ShiftSumActualCount -/
section

/-!
Counting the actual tail of the shifted sum. A large common divisor j of a
and l forces j² to divide n+h. The two singular cases n=0 and n+h=0
are charged separately so that no divisor bound is applied at zero.
-/
noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean
open scoped SchwartzMap FourierTransform
namespace GBLin.ShiftSum.Actual

private def window (X : ℕ) := Icc (-(2:ℤ)*X) (2*X)
private def multiples (R j : ℕ) := (Icc 1 R).filter (j ∣ ·)
private def hit (j : ℕ) (n : ℤ) : ℝ := if (j:ℤ) ∣ n then 1 else 0
private def unitWeight (q v : ℕ) (h n : ℤ) : ℝ :=
  if (q:ℤ) ∣ n ∧ (v:ℤ) ∣ n+h then 1 else 0

private theorem hit_nn (j : ℕ) (n : ℤ) : 0 ≤ hit j n := by
  unfold hit
  split <;> norm_num

private theorem hit_sum (S : Finset ℕ) (n : ℤ) :
    ∑ j ∈ S, hit j n = ((S.filter fun j : ℕ => (j:ℤ) ∣ n).card:ℝ) := by
  simp [hit]

private theorem hit_le (S : Finset ℕ) {n : ℤ} (hn : n ≠ 0) :
    ∑ j ∈ S, hit j n ≤ (n.natAbs.divisors.card:ℝ) := by
  rw [hit_sum]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp hj).2, by omega⟩

private theorem hit_lim {S : Finset ℕ} {L : ℕ} (hS : S ⊆ Icc 1 L) (n : ℤ) :
    ∑ j ∈ S, hit j n ≤ (L : ℝ) := by
  rw [hit_sum]
  apply Nat.cast_le.mpr
  refine (card_le_card ((filter_subset _ _).trans hS)).trans ?_
  simp

private theorem small_abs {X : ℕ} {n : ℤ} (hn : n ∈ window X) : n.natAbs ≤ 2*X := by
  obtain ⟨_, _⟩ := mem_Icc.mp hn
  omega

private theorem hit_sq {X j : ℕ} {h : ℤ} (hh : h.natAbs ≤ X) (hj : 0 < j) :
    ∑ n ∈ window X, hit (j^2) (n+h) ≤ 1 + 6*(X:ℝ)*(1/(j:ℝ)^2) := by
  let S := (window X).filter fun n => (↑(j^2:ℕ):ℤ) ∣ n+h
  let f (n : ℤ) := (n+h) / (↑(j^2:ℕ):ℤ)
  let V := 3*X / j^2
  have he {n : ℤ} (hn : n ∈ S) : f n * (↑(j^2:ℕ):ℤ) = n+h :=
    Int.ediv_mul_cancel (mem_filter.mp hn).2
  have hle : S.card ≤ (Icc (-(V:ℤ)) (V:ℤ)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro n hn
      have hv : (f n).natAbs ≤ V := by
        refine (Nat.le_div_iff_mul_le (by positivity : 0 < j^2)).mpr ?_
        have ha := congrArg Int.natAbs (he hn)
        rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
        rw [ha]
        have := small_abs (mem_filter.mp hn).1
        exact (Int.natAbs_add_le ..).trans (by omega)
      exact mem_Icc.mpr (by omega)
    · intro n hn m hm hnm
      have := he hn
      rw [hnm, he hm] at this
      exact (add_right_cancel this).symm
  have hcard : S.card ≤ 1 + 2*V := by
    rw [Int.card_Icc] at hle
    omega
  have hv : (V:ℝ) ≤ 3*(X:ℝ)/(j:ℝ)^2 := by
    have hz := Nat.cast_div_le (α := ℝ) (m := 3*X) (n := j^2)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hz
    exact hz
  have hs : ∑ n ∈ window X, hit (j^2) (n+h) = (S.card:ℝ) := by
    simp [hit, S]
  rw [hs]
  calc
    _ ≤ 1 + 2 * (V:ℝ) := by exact_mod_cast hcard
    _ ≤ 1 + 2 * (3*(X:ℝ)/(j:ℝ)^2) := by gcongr
    _ = _ := by ring

private def count (L R j : ℕ) (h n : ℤ) : ℝ :=
  ∑ q ∈ Icc 1 L, ∑ a ∈ multiples R j, ∑ l ∈ multiples R j, unitWeight q (a*l) h n

private theorem count_le (L R j : ℕ) (h n : ℤ) :
    count L R j h n ≤ (∑ q ∈ Icc 1 L, hit q n) *
      (∑ a ∈ multiples R j, hit a (n+h))^2 * hit (j^2) (n+h) := by
  rw [sq, ← mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  unfold count
  refine sum_le_sum fun q _ => sum_le_sum fun a ha => sum_le_sum fun l hl => ?_
  have hj : j^2 ∣ a*l := by
    rw [sq]
    exact mul_dvd_mul (mem_filter.mp ha).2 (mem_filter.mp hl).2
  unfold unitWeight
  split
  next hh =>
    have hdiv := Int.natCast_dvd.mp hh.2
    have ha' := Int.natCast_dvd.mpr ((dvd_mul_right a l).trans hdiv)
    have hl' := Int.natCast_dvd.mpr ((dvd_mul_left l a).trans hdiv)
    have hj' := Int.natCast_dvd.mpr (hj.trans hdiv)
    simp only [hit, hh.1, ha', hl', hj', ite_true, mul_one, le_refl]
  exact mul_nonneg (mul_nonneg (mul_nonneg (hit_nn ..) (hit_nn ..)) (hit_nn ..)) (hit_nn ..)

private theorem count_bound {X : ℕ} {h : ℤ} {D : ℝ} (hd : 1 ≤ D)
    (hD : ∀ u : ℕ, 1 ≤ u → u ≤ 3*X → (u.divisors.card : ℝ) ≤ D)
    (hh : h ≠ 0) (hh' : h.natAbs ≤ X) (L R j : ℕ) {n : ℤ} (hn : n ∈ window X) :
    count L R j h n ≤ ((if n = 0 then (L:ℝ) else 0) +
      (if n = -h then (R:ℝ)^2 else 0) + hit (j^2) (n+h)) * D^3 := by
  have hn' := small_abs hn
  have hnh := (Int.natAbs_add_le n h).trans (by omega : n.natAbs + h.natAbs ≤ 3*X)
  have hq : ∑ q ∈ Icc 1 L, hit q n ≤ if n = 0 then (L:ℝ) else D := by
    split
    · exact hit_lim (by exact subset_rfl) _
    next h0 => exact (hit_le _ h0).trans (hD _ (by omega) (by omega))
  have ha : ∑ a ∈ multiples R j, hit a (n+h) ≤ if n = -h then (R:ℝ) else D := by
    split
    · exact hit_lim (filter_subset _ _) _
    next h0 => exact (hit_le _ (show n+h ≠ 0 by omega)).trans (hD _ (by omega) hnh)
  have hnn := zero_le_one.trans hd
  have hu := hit_nn (j^2) (n+h)
  have hh1 : hit (j^2) (n+h) ≤ 1 := by unfold hit; split <;> norm_num
  refine (count_le L R j h n).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hq
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => hit_nn ..) ha 2) (by positivity)
    (by split <;> positivity)) hu).trans ?_
  by_cases h0 : n = 0
  · have he : n ≠ -h := by omega
    rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right he, ite_eq_right he, add_zero]
    refine (mul_le_of_le_one_right (by positivity) hh1).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right hu) (pow_le_pow_right₀ hd (by decide))
      (by positivity) (by positivity)
  rw [ite_eq_right h0, ite_eq_right h0, zero_add]
  by_cases he : n = -h
  · rw [ite_eq_left he, ite_eq_left he]
    refine (mul_le_of_le_one_right (by positivity) hh1).trans ?_
    rw [mul_comm D]
    exact mul_le_mul (le_add_of_nonneg_right hu) (le_self_pow₀ hd (by decide))
      hnn (by positivity)
  rw [ite_eq_right he, ite_eq_right he, zero_add]
  exact le_of_eq (by ring)

private theorem sum_bound {X j : ℕ} {h : ℤ} {D : ℝ} (hd : 1 ≤ D)
    (hD : ∀ u : ℕ, 1 ≤ u → u ≤ 3*X → (u.divisors.card : ℝ) ≤ D)
    (hh : h ≠ 0) (hh' : h.natAbs ≤ X) (L R : ℕ) (hj : 0 < j) :
    ∑ n ∈ window X, count L R j h n ≤
      ((L:ℝ) + (R:ℝ)^2 + (1 + 6*X*(1/(j:ℝ)^2))) * D^3 := by
  refine (sum_le_sum (fun _ hn => count_bound hd hD hh hh' L R j hn)).trans ?_
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hd) _)
  exact add_le_add (add_le_add (by split <;> first | exact le_rfl | positivity)
    (by split <;> first | exact le_rfl | positivity)) (hit_sq hh' hj)

private theorem actual_bound (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    {B : ℝ} (hB : ∀ x : ℝ, ‖w x‖ ≤ B)
    {X : ℕ} (hX : 1 ≤ X) (h : ℤ) (q v : ℕ) :
    ‖actual w X h q v‖ ≤ ∑ n ∈ window X, B * unitWeight q v h n := by
  have hX' : (0:ℝ) < X := by exact_mod_cast hX
  unfold actual
  rw [tsum_eq_sum (s := window X) _]
  · refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    unfold unitWeight
    split
    · simpa using hB ((n:ℝ)/X)
    · simp
  intro n hn
  split
  · by_contra hv
    have ht := hw _ hv
    rw [abs_div, abs_of_pos hX', div_le_iff₀ hX'] at ht
    have ha : |n| ≤ 2 * (X:ℤ) := by exact_mod_cast ht
    rw [abs_le] at ha
    exact hn (mem_Icc.mpr (by omega))
  rfl

theorem block_bound (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    {B D : ℝ} (hB : ∀ x : ℝ, ‖w x‖ ≤ B) (hd : 1 ≤ D)
    {X j : ℕ} {h : ℤ} (hX : 1 ≤ X)
    (hD : ∀ u : ℕ, 1 ≤ u → u ≤ 3*X → (u.divisors.card : ℝ) ≤ D)
    (hh : h ≠ 0) (hh' : h.natAbs ≤ X) (L R : ℕ) (hj : 0 < j) :
    ∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
      ∑ l ∈ (Icc 1 R).filter (j ∣ ·), ‖actual w X h q (a*l)‖ ≤
      B * (((L:ℝ) + (R:ℝ)^2 + (1 + 6*X*(1/(j:ℝ)^2))) * D^3) := by
  refine (sum_le_sum fun q _ => sum_le_sum fun a _ => sum_le_sum fun l _ =>
    actual_bound w hw hB hX h q (a*l)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bound hd hD hh hh' L R hj)
    ((norm_nonneg _).trans (hB 0)))
  unfold count multiples
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := window X)]
  refine le_of_eq (sum_congr rfl fun q _ => ?_)
  rw [sum_comm (s := window X)]
  refine sum_congr rfl fun a _ => ?_
  exact sum_comm

end GBLin.ShiftSum.Actual

end

end

/- ShiftSumActualTail -/
section

/-! Two estimates shared by the actual and model tails. The reciprocal
square comparison adapts TupleSieveLocal, following bebr2's
GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms
(3d66228a124229649a7c69a2420d669724ac1ba8, blk7_euler). -/

open Finset
namespace GBLin.ShiftSum

theorem reciprocal_tail {J R : ℕ} (hJ : 0 < J) :
    ∑ j ∈ Ioc J R, (1:ℝ) / (j:ℝ)^2 ≤ 1 / J := by
  by_cases h : J ≤ R
  · let F (j : ℕ) : ℝ := -1 / ((j : ℝ) - 1)
    have he : Ioc J R = Ico (J+1) (R+1) := by
      ext j
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [he]
    calc
      _ ≤ ∑ j ∈ Ico (J+1) (R+1), (F (j+1) - F j) := by
        apply sum_le_sum
        intro j hj
        have hj' : (1 : ℝ) < j := by
          exact_mod_cast lt_of_le_of_lt hJ (mem_Ico.mp hj).1
        have hx : (0:ℝ) < j := by linarith
        have hy : 0 < (j:ℝ) - 1 := by linarith
        simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        field_simp
        linarith
      _ = F (R+1) - F (J+1) := sum_Ico_sub F (by omega)
      _ ≤ _ := by
        simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_div]
        linarith [show 0 ≤ (1:ℝ) / R by positivity]
  rw [Ioc_eq_empty (by omega : ¬ J < R), sum_empty]
  positivity

theorem scale_reciprocal {X : ℕ} (hX : 1 ≤ X) :
    1 / ((⌊(X:ℝ)^(0.000004:ℝ)⌋₊:ℕ):ℝ) ≤ 2 / (X:ℝ)^(0.000004:ℝ) := by
  let V := (X:ℝ)^(0.000004:ℝ)
  have hv : 1 ≤ V := Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
  have hv' : 0 < V := zero_lt_one.trans_le hv
  have hh : (1:ℝ) ≤ ⌊V⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hv
  change 1 / (⌊V⌋₊:ℝ) ≤ 2 / V
  rw [div_le_div_iff₀ (zero_lt_one.trans_le hh) hv']
  linarith [Nat.lt_floor_add_one V]

end GBLin.ShiftSum

end

/- ShiftSumActual -/
section

/-! Summation of the large common-factor tail in the actual shifted sum.
We assign 10⁻⁶ in the exponent to three pointwise divisor factors. -/
noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean
open scoped SchwartzMap FourierTransform
namespace GBLin.ShiftSum

private theorem tail_budget {X L R : ℕ} (hX : 1 ≤ X) (hL : (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ))
    (hR : (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ)) :
    ∑ j ∈ Ioc ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ R,
      ((L:ℝ) + (R:ℝ)^2 + (1 + 6*X*(1/(j:ℝ)^2))) ≤
      15*(X:ℝ)^(0.999996:ℝ) := by
  let J := ⌊(X:ℝ)^(0.000004:ℝ)⌋₊
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := zero_lt_one.trans_le hx
  have hJ : 0 < J := Nat.floor_pos.mpr (Real.one_le_rpow hx (by norm_num))
  have hsr := (reciprocal_tail (R:=R) hJ).trans (scale_reciprocal hX)
  have hsize : ((Ioc J R).card:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) := by
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le R J)).trans hR
  have hR2 : (R:ℝ)^2 ≤ (X:ℝ)^(0.5714:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hR 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have h1 : 1 ≤ (X:ℝ)^(0.5714:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hrow : (L:ℝ) + (R:ℝ)^2 + 1 ≤ 3*(X:ℝ)^(0.5714:ℝ) := by linarith
  have hdiag : ((Ioc J R).card:ℝ) * ((L:ℝ) + (R:ℝ)^2 + 1) ≤ 3*(X:ℝ)^(0.999996:ℝ) := by
    refine (mul_le_mul hsize hrow (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add hx0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by norm_num)
  have hmain : 6*(X:ℝ)*(∑ j ∈ Ioc J R, (1:ℝ)/(j:ℝ)^2) ≤ 12*(X:ℝ)^(0.999996:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hsr (by positivity : (0:ℝ) ≤ 6*X)).trans_eq ?_
    rw [← mul_div_assoc, div_eq_iff (by positivity), mul_assoc (12:ℝ),
      ← Real.rpow_add hx0]
    norm_num
    ring
  rw [sum_add_distrib, sum_const, sum_add_distrib, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← Finset.mul_sum]
  change ((Ioc J R).card:ℝ) * _ + (((Ioc J R).card:ℝ) * 1 +
    6 * X * (∑ j ∈ Ioc J R, (1:ℝ)/(j:ℝ)^2)) ≤ _
  linarith only [hdiag, hmain]

/-- The actual tail, including the n=0 and n+h=0 terms. -/
theorem tail_actual (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → h.natAbs ≤ X → (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) →
      (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      tail (actual w X h) L R ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ ≤
        C * (X:ℝ)^(0.999997:ℝ) := by
  let B := (SchwartzMap.seminorm ℝ 0 0) w + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  have hb (t : ℝ) : ‖w t‖ ≤ B :=
    (SchwartzMap.norm_le_seminorm ℝ w t).trans (le_add_of_nonneg_right zero_le_one)
  let ε := (0.000001:ℝ) / 3
  have he : 0 < ε := by norm_num [ε]
  obtain ⟨M, hM, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow ε he
  let K := M * (3:ℝ)^ε
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hM
    (Real.one_le_rpow (by norm_num) he.le)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨B * 15 * K^3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  intro h L R hh hh' hL hR
  let D := K * (X:ℝ)^ε
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hx he.le)
  have hd' := zero_lt_one.trans_le hd
  have hD (u : ℕ) (hu : 1 ≤ u) (hu' : u ≤ 3*X) : (u.divisors.card:ℝ) ≤ D := by
    refine (hdiv u hu).trans ?_
    unfold D K
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hx0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu') he.le) (zero_le_one.trans hM)
  unfold tail
  refine (sum_le_sum (fun j hj => Actual.block_bound w hw hb hd hX hD hh hh' L R
    ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1))).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tail_budget hX hL hR)
    (by positivity : 0 ≤ D^3)) hB.le).trans_eq ?_
  unfold D
  rw [mul_pow, ← Real.rpow_mul_natCast hx0.le,
    show (0.999997:ℝ) = 0.999996 + ε*(↑(3:ℕ):ℝ) by norm_num [ε],
    Real.rpow_add hx0]
  ring

end GBLin.ShiftSum

end

end

/- ShiftSumMobiusCut -/
section

/-! Expanding the common-divisor restriction and splitting the resulting
sum into complete bilinear forms and a positive tail. -/

noncomputable section
open Finset ArithmeticFunction
namespace GBLin.ShiftSum

private def mask (j : ℕ) (β : ℕ → ℂ) (n : ℕ) : ℂ := if j ∣ n then β n else 0

private theorem mask_bound (j : ℕ) {β : ℕ → ℂ} (hb : ∀ n, ‖β n‖ ≤ 1) (n : ℕ) :
    ‖mask j β n‖ ≤ 1 := by
  unfold mask
  split
  · exact hb n
  · simp

private theorem divisor_expansion {R a l : ℕ} (ha : a ∈ Icc 1 R)
    (A B : ℂ) (β γ : ℕ → ℂ) :
    (∑ j ∈ Icc 1 R, (moebius j : ℂ) * (A * mask j β a * mask j γ l * B)) =
      if a.Coprime l then A * β a * γ l * B else 0 := by
  obtain ⟨ha1, haR⟩ := mem_Icc.mp ha
  have hpos : 0 < a.gcd l := Nat.gcd_pos_of_pos_left l ha1
  have hset : (Icc 1 R).filter (fun j => j ∣ a ∧ j ∣ l) = (a.gcd l).divisors := by
    ext j
    rw [mem_filter, mem_Icc, Nat.mem_divisors, and_iff_left hpos.ne', Nat.dvd_gcd_iff]
    exact ⟨fun h => h.2, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 ha1,
      (Nat.le_of_dvd ha1 h.1).trans haR⟩, h⟩⟩
  have hsum : (∑ j ∈ (a.gcd l).divisors, moebius j) = if a.Coprime l then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  calc
    _ = ((∑ j ∈ (a.gcd l).divisors, moebius j : ℤ) : ℂ) * (A * β a * γ l * B) := by
      rw [← hset, Int.cast_sum, sum_mul, sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : j ∣ a <;> by_cases h' : j ∣ l <;> simp [mask, h, h']
    _ = _ := by rw [hsum]; split <;> simp

private theorem restricted_eq (F : ℕ → ℕ → ℂ) (L R : ℕ) (α β γ : ℕ → ℂ) :
    restricted F L R α β γ =
      ∑ j ∈ Icc 1 R, (moebius j : ℂ) * total F L R α (mask j β) (mask j γ) := by
  unfold restricted total
  simp_rw [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => divisor_expansion ha (α q) (F q (a*l)) β γ

private theorem norm_moebius_mul (j : ℕ) (z : ℂ) : ‖(moebius j : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast abs_moebius_le_one)

private theorem norm_masked (F : ℕ → ℕ → ℂ) (L R j : ℕ)
    (α β γ : ℕ → ℂ) (ha : ∀ n, ‖α n‖ ≤ 1)
    (hb : ∀ n, ‖β n‖ ≤ 1) (hc : ∀ n, ‖γ n‖ ≤ 1) :
    ‖total F L R α (mask j β) (mask j γ)‖ ≤
      ∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
        ∑ l ∈ (Icc 1 R).filter (j ∣ ·), ‖F q (a*l)‖ := by
  unfold total
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  rw [sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  by_cases h : j ∣ a
  · rw [ite_eq_left h, sum_filter]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    by_cases h' : j ∣ l
    · simp only [mask, h, h', ite_true, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      exact (mul_le_of_le_one_right (by positivity) (hc _)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans (ha _))
    · simp [mask, h']
  · simp [mask, h]

theorem mobius_bound {F : ℕ → ℕ → ℂ} {L R J : ℕ} {Y : ℝ}
    (hy : 0 ≤ Y) (hf : TotalBound F L R Y)
    (α β γ : ℕ → ℂ) (ha : ∀ n, ‖α n‖ ≤ 1)
    (hb : ∀ n, ‖β n‖ ≤ 1) (hc : ∀ n, ‖γ n‖ ≤ 1) :
    ‖restricted F L R α β γ‖ ≤ J * Y + tail F L R J := by
  have hs : Icc 1 R = Icc 1 (min J R) ∪ Ioc J R := by
    ext j
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (min J R)) (Ioc J R) := by
    rw [disjoint_left]
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [restricted_eq, hs, sum_union hd]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Icc 1 (min J R), Y := by
        exact sum_le_sum fun j _ => (norm_moebius_mul j _).trans
          (hf α _ _ ha (mask_bound j hb) (mask_bound j hc))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) hy
  · exact (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
      (norm_moebius_mul j _).trans (norm_masked F L R j α β γ ha hb hc))

end GBLin.ShiftSum

end

end

/- ShiftSumMobius -/
section

/-!
The main-term tail for the Möbius expansion. The divisor-pair injection
and the harmonic estimate adapt SplitGeoAgg. The common divisor in the
local density is controlled by gcd(|h|, q), independently of a and l.
-/

noncomputable section
open Filter Finset
namespace GBLin.ShiftSum

private def harm (X : ℕ) : ℝ := ∑ q ∈ Icc 1 X, 1 / (q:ℝ)

private theorem harm_nonneg (X : ℕ) : 0 ≤ harm X :=
  sum_nonneg fun _ _ => by positivity

private theorem density_norm (h : ℤ) {q : ℕ} (hq : 0 < q) (a l : ℕ) :
    ‖(density h q (a*l) : ℂ)‖ ≤
      (h.natAbs.gcd q : ℝ) / q * (1 / (a:ℝ)) * (1 / (l:ℝ)) := by
  rw [Complex.norm_real, Real.norm_eq_abs, density]
  split
  next hd =>
    have hdiv := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hd) (Nat.gcd_dvd_left _ _)
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right h.natAbs hq) hdiv
    rw [abs_of_nonneg (by positivity)]
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  next => rw [abs_zero]; positivity

private theorem gcd_harm {X L A : ℕ} (hL : L ≤ X) (hA : A ≠ 0) :
    (∑ q ∈ Icc 1 L, (A.gcd q:ℝ) / q) ≤ (A.divisors.card:ℝ) * harm X := by
  let f (j : ℕ) := (A.gcd j, j / A.gcd j)
  have he (j : ℕ) : (f j).1 * (f j).2 = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right A j)
  have hp {j : ℕ} (hj : 0 < j) : 0 < (f j).2 :=
    Nat.div_pos (Nat.le_of_dvd hj (Nat.gcd_dvd_right A j))
      (Nat.gcd_pos_of_pos_right _ hj)
  calc
    _ ≤ ∑ p ∈ A.divisors ×ˢ Icc 1 X, 1/(p.2:ℝ) := by
      apply sum_le_sum_of_injOn f
      · intro i _ j _ hij
        rw [← he i, hij, he]
      · intro p hp'
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hp'
        obtain ⟨h,h'⟩ := mem_Icc.mp hj
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left A j,hA⟩,
          mem_Icc.mpr ⟨hp h, (Nat.div_le_self _ _).trans (h'.trans hL)⟩⟩
      · intro j hj
        have hx : 0 < j := (mem_Icc.mp hj).1
        have hy := hp hx
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast (he j).le
      · intro _ _ _; positivity
    _ = _ := by simp only [harm, sum_product, sum_const, nsmul_eq_mul]

private theorem multiple_harm {X R j : ℕ} (hR : R ≤ X) (hj : 0 < j) :
    (∑ a ∈ (Icc 1 R).filter (j ∣ ·), 1/(a:ℝ)) ≤ harm X * (1/(j:ℝ)) := by
  rw [harm, sum_mul]
  apply sum_le_sum_of_injOn (fun a => a / j)
  · intro a ha b hb hab
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (fun n => j*n) hab).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨h, hd⟩ := mem_filter.mp ha
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hj,
      (Nat.div_le_self _ _).trans (h₂.trans hR)⟩
  · intro a ha
    have he := Nat.div_mul_cancel (mem_filter.mp ha).2
    rw [one_div, one_div, one_div, ← mul_inv, ← Nat.cast_mul, he]
  · intro _ _ _; positivity

private theorem row_density {X L R j : ℕ} {h : ℤ}
    (hL : L ≤ X) (hR : R ≤ X) (hh : h ≠ 0) (hj : 0 < j) :
    (∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
      ∑ l ∈ (Icc 1 R).filter (j ∣ ·), ‖(density h q (a*l) : ℂ)‖) ≤
    (h.natAbs.divisors.card:ℝ) * (harm X)^3 * (1/(j:ℝ)^2) := by
  have hx := harm_nonneg X
  calc
    _ ≤ ∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
        ∑ l ∈ (Icc 1 R).filter (j ∣ ·),
          (h.natAbs.gcd q : ℝ) / q * (1 / (a:ℝ)) * (1 / (l:ℝ)) := by
      exact sum_le_sum fun q hq => sum_le_sum fun a _ =>
        sum_le_sum fun l _ => density_norm h (mem_Icc.mp hq).1 a l
    _ = (∑ q ∈ Icc 1 L, (h.natAbs.gcd q:ℝ) / q) *
        (∑ a ∈ (Icc 1 R).filter (j ∣ ·), 1/(a:ℝ))^2 := by
      simp_rw [← mul_sum, ← sum_mul, ← mul_sum, ← sum_mul]
      ring
    _ ≤ (h.natAbs.divisors.card:ℝ) * harm X * (harm X * (1/(j:ℝ)))^2 := by
      have hk := gcd_harm hL (Int.natAbs_ne_zero.mpr hh)
      have ht := multiple_harm hR hj
      gcongr
    _ = _ := by ring

private theorem tail_density_raw {X L R : ℕ} {h : ℤ} (hX : 1 ≤ X)
    (hL : L ≤ X) (hR : R ≤ X) (hh : h ≠ 0) :
    tail (fun q v => (density h q v : ℂ)) L R ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ ≤
      (h.natAbs.divisors.card:ℝ) * (harm X)^3 * (2 / (X:ℝ)^(0.000004:ℝ)) := by
  have hs := scale_reciprocal hX
  have hp : 0 < ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ :=
    Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hX) (by norm_num))
  have hx := harm_nonneg X
  refine (sum_le_sum (fun j hj =>
    row_density hL hR hh (Nat.zero_lt_of_lt (mem_Ioc.mp hj).1))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((reciprocal_tail hp).trans hs) (by positivity)

private theorem harmonic_le {η : ℝ} (hη : 0 < η) {X : ℕ} (hX : 1 ≤ X) :
    harm X ≤ (1 + η⁻¹) * (X:ℝ)^η := by
  have hh := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  simp only [harm, one_div]
  have h1 := Real.one_le_rpow (show (1:ℝ) ≤ X by exact_mod_cast hX) hη.le
  exact hh.trans ((add_le_add h1 (Real.log_le_rpow_div (Nat.cast_nonneg X) hη)).trans_eq
    (by ring))

theorem tail_density :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → h.natAbs ≤ X → L ≤ X → R ≤ X →
      tail (fun q v => (density h q v : ℂ)) L R ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ ≤
        C * (X:ℝ)^(-(0.000003:ℝ)) := by
  let η : ℝ := 0.00000025
  have hη : 0 < η := by norm_num [η]
  obtain ⟨M, hm, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow η hη
  have hM := zero_lt_one.trans_le hm
  refine ⟨2 * M * (1 + η⁻¹)^3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  intro h L R hh hhX hL hR
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  have hd : (h.natAbs.divisors.card:ℝ) ≤ M * (X:ℝ)^η := by
    refine (hdiv h.natAbs (Int.natAbs_pos.mpr hh)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hhX) hη.le) hM.le
  have hharm := harmonic_le hη hX
  have hpos := harm_nonneg X
  refine (tail_density_raw hX hL hR hh).trans ?_
  calc
    _ ≤ M * (X:ℝ)^η * ((1 + η⁻¹) * (X:ℝ)^η)^3 * (2 / (X:ℝ)^(0.000004:ℝ)) := by
      gcongr
    _ = _ := by
      rw [show -(0.000003:ℝ) = η * ((4:ℕ):ℝ) - (0.000004:ℝ) by norm_num [η],
        Real.rpow_sub hx, Real.rpow_mul_natCast hx.le]
      ring

end GBLin.ShiftSum

end

end

/- ShiftSum -/
section

/-! The shifted two-factor sum. The interval length and the two sieve
lengths are independent, and the coefficients can vary with the displacement.
All estimates are uniform in the signed nonzero displacement. -/

noncomputable section
open Filter MeasureTheory Finset Dwork.Tau.Mean
open scoped SchwartzMap
namespace GBLin.ShiftSum

private theorem tail_err (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (L R J : ℕ) :
    tail (err w X h) L R J ≤ tail (actual w X h) L R J +
      (X:ℝ) * ‖∫ t : ℝ, w t‖ * tail (fun q v => (density h q v : ℂ)) L R J := by
  unfold tail
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun q _ => sum_le_sum fun a _ =>
    sum_le_sum fun l _ => ?_
  unfold err
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  exact le_of_eq (by ring)

private theorem combine {X A B C M : ℝ} (hx : 1 ≤ X)
    (ha : 0 < A) {J : ℕ} (hj : (J:ℝ) ≤ X^(0.000004:ℝ)) :
    J*(A * X^(0.99999:ℝ)) + (B * X^(0.999997:ℝ) + X*M*(C*X^(-(0.000003:ℝ)))) ≤
      (A+B+M*C)*X^(0.999997:ℝ) := by
  have hp : 0 < X := by linarith
  have hd : X*M*(C*X^(-(0.000003:ℝ))) = M*C*X^(0.999997:ℝ) := by
    rw [show (0.999997:ℝ) = -0.000003 + 1 by norm_num,Real.rpow_add_one hp.ne']
    ring
  rw [hd,add_mul,add_mul,add_assoc]
  refine add_le_add_left ?_ _
  calc
    _ ≤ X^(0.000004:ℝ) * (A * X^(0.99999:ℝ)) := by gcongr
    _ = A * X^(0.999994:ℝ) := by
      rw [mul_left_comm,← Real.rpow_add hp]
      norm_num
    _ ≤ A * X^(0.999997:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) ha.le

private theorem shifted_of_bounds (w : 𝓢(ℝ, ℂ))
    (hf : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      TotalBound (err w X h) L R (C * (X:ℝ)^(0.99999:ℝ)))
    (ht : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → h.natAbs ≤ X → (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) →
      (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      tail (actual w X h) L R ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ ≤
        C * (X:ℝ)^(0.999997:ℝ))
    (hd : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → h.natAbs ≤ X → L ≤ X → R ≤ X →
      tail (fun q v => (density h q v : ℂ)) L R ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ ≤
        C * (X:ℝ)^(-(0.000003:ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖restricted (err w X h) L R α β γ‖ ≤ C * (X:ℝ)^(0.999997:ℝ) := by
  obtain ⟨A,hA,hf'⟩ := hf
  obtain ⟨B,hB,ht'⟩ := ht
  obtain ⟨C,hC,hd'⟩ := hd
  refine ⟨A+B+‖∫ t : ℝ, w t‖*C, by positivity, ?_⟩
  filter_upwards [hf',ht',hd',eventually_ge_atTop 1] with X hF hT hD hX
  intro h L R hh hsize hL hR α β γ hα hβ hγ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have h₁ : h.natAbs ≤ X := by
    exact_mod_cast hsize.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  have h₂ : L ≤ X := by
    exact_mod_cast hL.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  have h₃ : R ≤ X := by
    exact_mod_cast hR.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  let J := ⌊(X:ℝ)^(0.000004:ℝ)⌋₊
  have hfree := hF hh hsize hL hR
  refine (mobius_bound (J := J) (by positivity) hfree α β γ hα hβ hγ).trans ?_
  have htail := (tail_err w X h L R J).trans (add_le_add (hT hh h₁ hL hR)
    (mul_le_mul_of_nonneg_left (hD hh h₁ h₂ h₃) (by positivity)))
  exact (add_le_add_right htail _).trans (combine hx hA (Nat.floor_le (by positivity)))

private theorem factor_norm {A : ℝ} (ha : 0 ≤ A) {s : Finset ℕ} {f : ℕ → ℂ}
    (hf : ∀ n ∈ s, ‖f n‖ ≤ A) :
    ∃ f' : ℕ → ℂ, (∀ n, ‖f' n‖ ≤ 1) ∧ ∀ n ∈ s, f n = (A:ℂ) * f' n := by
  rcases ha.eq_or_lt with ha|ha
  · subst A
    refine ⟨fun _ => 0, fun _ => by simp, fun n hn => ?_⟩
    simpa using norm_le_zero_iff.mp (hf n hn)
  refine ⟨fun n => if n ∈ s then f n / A else 0, ?_, ?_⟩
  · intro n
    dsimp only
    split
    · rename_i hn
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact (div_le_one ha).mpr (hf n hn)
    · simp
  · intro n hn
    simp only [hn,↓reduceIte]; rw [mul_div_cancel₀ _ (by exact_mod_cast ha.ne')]

theorem amplify {F : ℕ → ℕ → ℂ} {L R : ℕ} {Y : ℝ}
    (hf : ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖restricted F L R α β γ‖ ≤ Y)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (α β γ : ℕ → ℂ) (hα : ∀ q ∈ Icc 1 L, ‖α q‖ ≤ A)
    (hβ : ∀ a ∈ Icc 1 R, ‖β a‖ ≤ B) (hγ : ∀ b ∈ Icc 1 R, ‖γ b‖ ≤ C) :
    ‖restricted F L R α β γ‖ ≤ A*B*C*Y := by
  obtain ⟨α',ha',hea⟩ := factor_norm ha hα
  obtain ⟨β',hb',heb⟩ := factor_norm hb hβ
  obtain ⟨γ',hc',hec⟩ := factor_norm hc hγ
  have eq : restricted F L R α β γ =
      ((A:ℂ)*B*C)*restricted F L R α' β' γ' := by
    unfold restricted
    simp only [mul_sum]
    refine sum_congr rfl fun q hq => sum_congr rfl fun a h₁ => sum_congr rfl fun l h₂ => ?_
    rw [hea q hq,heb a h₁,hec l h₂]
    split <;> ring
  rw [eq,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hf _ _ _ ha' hb' hc') (by positivity)


theorem unrestricted (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      TotalBound (err w X h) L R (C * (X:ℝ)^(0.99999:ℝ)) :=
  unrestricted_of_boxed w (boxed w)

theorem shifted (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖restricted (err w X h) L R α β γ‖ ≤ C * (X:ℝ)^(0.999997:ℝ) :=
  shifted_of_bounds w (unrestricted w) (tail_actual w hw) tail_density

theorem shifted_bound (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ) → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      ∀ {A B C : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C →
      ∀ α β γ : ℕ → ℂ, (∀ q ∈ Icc 1 L, ‖α q‖ ≤ A) →
      (∀ a ∈ Icc 1 R, ‖β a‖ ≤ B) → (∀ l ∈ Icc 1 R, ‖γ l‖ ≤ C) →
      ‖restricted (err w X h) L R α β γ‖ ≤ A*B*C*(K * (X:ℝ)^(0.999997:ℝ)) := by
  obtain ⟨K,hK,hk⟩ := shifted w hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with X hx
  intro h L R hh hhx hl hr A B C hA hB hC
  exact amplify (hx hh hhx hl hr) hA hB hC

end GBLin.ShiftSum

end

end
