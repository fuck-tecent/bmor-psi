import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.PerronBudget

open Filter Finset
noncomputable section
namespace GoldbachPowers113.PerronBoundary

def centralLo (N : ℕ) := (N+3)/4
def centralHi (N : ℕ) := 3*N/4

theorem central_iff (N y : ℕ) : (centralLo N ≤ y ∧ y ≤ centralHi N) ↔ N≤4*y ∧ 4*y≤3*N := by
  unfold centralLo centralHi; omega

theorem cutoff_height (G : ℝ) (hG : 0<G) : ∀ᶠ N : ℕ in atTop,
    let L := Real.log (N:ℝ)
    let T := L^G
    let α := (centralLo N:ℝ)-1/2
    let β := ((centralHi N+1:ℕ):ℝ)-1/2
    let A := Real.log (β/α)+2*Real.log T+3
    0 ≤ A ∧ A ≤ L^(1/100:ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let K := Real.log 8+3+2*G
  filter_upwards [hl.eventually (log_subpower (by norm_num : (0:ℝ)<1/100) K),
      hl.eventually_ge_atTop 1,eventually_ge_atTop (32:ℕ)] with N hk hL hN
  intro L T α β A
  have hlp : 0<L := by change 1≤L at hL; linarith
  have hlL := Real.log_nonneg hL
  have hlo : N ≤ 4*centralLo N := by dsimp [centralLo]; omega
  have hhi : centralHi N+1 ≤ N := by dsimp [centralHi]; omega
  have hord : centralLo N ≤ centralHi N := by dsimp [centralLo,centralHi]; omega
  have hlo' : (N:ℝ) ≤ 4*centralLo N := by exact_mod_cast hlo
  have hhi' : (centralHi N:ℝ)+1 ≤ N := by exact_mod_cast hhi
  have hord' : (centralLo N:ℝ)≤centralHi N := by exact_mod_cast hord
  have hN' : (32:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0<α := by dsimp [α]; linarith
  have hβ : α≤β := by dsimp [α,β]; push_cast; linarith
  have hu : β/α ≤ 8 := by
    apply (div_le_iff₀ hp).mpr; dsimp [α,β]; push_cast; linarith
  have h1 := (one_le_div hp).mpr hβ
  have h1' := Real.log_nonneg h1
  have hlog := Real.log_le_log (by linarith : 0 < β/α) hu
  have ht : Real.log T = G*Real.log L := Real.log_rpow hlp _
  change 0≤ Real.log (β/α)+2*Real.log T+3 ∧ _ ≤ _
  dsimp only [A]
  rw [ht]
  have hlg : 0≤Real.log 8 := by positivity
  change 0≤Real.log L at hlL
  have hg' := mul_nonneg hG.le hlL
  have hs : Real.log (β/α)+2*(G*Real.log L)+3 ≤ K*(1+Real.log L) := by
    dsimp [K]; nlinarith only [hlog,hG,hlL,mul_nonneg hlg hlL]
  exact ⟨by linarith,hs.trans hk⟩

theorem box_with_height {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
    ∀ (s r : Finset ℕ) (f : ℕ → ℕ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ m ∈ s, 1 ≤ m) → (∀ n ∈ r, 1 ≤ n) → (∀ m ∈ s, ∀ n ∈ r, m*n ≤ N) →
    ((s.card:ℝ)*r.card ≤ 4*N) →
    (∀ m ∈ s, ∀ n ∈ r, ‖f m n‖ ≤ L^d) →
    (∀ t : ℝ, |t|≤L^(3*d+28) →
      ‖∑ m ∈ s, ∑ n ∈ r, f m n *((m:ℂ)^(Complex.I*(t:ℂ))*(n:ℂ)^(Complex.I*(t:ℂ)))‖ ≤ B) →
    ‖∑ m ∈ s, ∑ n ∈ r, (if N≤4*(m*n) ∧ 4*(m*n)≤3*N then f m n else 0)‖ ≤
      L^(1/100:ℝ)*B+32*N*L^(-7:ℝ) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tau_budget,width_budget d,cutoff_height (3*d+28) (by linarith),hl.eventually_ge_atTop 1,
      eventually_ge_atTop (32:ℕ)] with N hτ hH hA hL hN
  intro L s r f B hB hs hr hprod hcard hsup hmode
  let H := edgeWidth N d
  let T := L^(3*d+28)
  let α := (centralLo N:ℝ)-1/2
  let β := ((centralHi N+1:ℕ):ℝ)-1/2
  let A := Real.log (β/α)+2*Real.log T+3
  obtain ⟨hA0,hA1⟩ := hA
  change 0≤A at hA0
  change A≤L^(1/100:ℝ) at hA1
  have hAL : A ≤ L := hA1.trans (by simpa using (Real.rpow_le_rpow_of_exponent_le (x:=L) hL (by norm_num : (1/100:ℝ)≤1)))
  have hHH : (1:ℝ) ≤ H := hH.1.trans hH.2.1
  have hp := perron_box (u:=centralLo N) (v:=centralHi N) (H:=H) s r f T B (L^d)
    (by dsimp [centralLo]; omega) (by dsimp [centralHi,centralLo]; omega) (by dsimp [centralHi]; omega)
    (by exact_mod_cast hHH) (Real.one_le_rpow hL (by linarith)) (by positivity) hs hr hprod hmode hsup
  simp only [central_iff] at hp
  apply hp.trans
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hA1] : A-1 ≤ L^(1/100:ℝ)) hB)
    (error_budget (Nat.cast_nonneg N) hL hH.1 hH.2.1 hH.2.2 (sum_nonneg fun _ _ => sq_nonneg _) hτ
       (by positivity) hcard hA0 hAL (by positivity) le_rfl)

end GoldbachPowers113.PerronBoundary
