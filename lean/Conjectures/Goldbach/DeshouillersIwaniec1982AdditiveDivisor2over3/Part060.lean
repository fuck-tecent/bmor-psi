import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part059
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part051
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part057

section
namespace DiAdditiveResearch.Arithmetic
open Real Set
noncomputable section

theorem retained_transverse_mem {M Δ T η : ℝ} {g i j : ℕ} (hg : 0 < g)
    {k l : ℤ} (h : retainedMode M Δ T g (i,j) k l) :
    let L := transverseCutoff M η (2^j) g i k
    l ∈ Finset.Icc (-⌊L⌋) ⌊L⌋ := by
  let R := (2:ℝ)^j
  have hr : 0 < R := by dsimp [R];positivity
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have hb : |(l:ℝ)| *g*R^2 < 64*|(k:ℝ)| *M := lt_of_not_ge (fun he => h.1.2 (Or.inr (Or.inl he)))
  have hb' : |(l:ℝ)| ≤ 64*|(k:ℝ)| *M/((g:ℝ)*R^2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hb,mul_assoc |(l:ℝ)| (g:ℝ) (R^2)])
  have ht : |(l:ℝ)| ≤ transverseCutoff M η (2^j) g i k := hb'.trans ((le_max_left ..).trans (le_max_right ..))
  rw [← Int.cast_abs,← Int.le_floor,abs_le] at ht
  exact Finset.mem_Icc.mpr ⟨by linarith [ht.1],ht.2⟩

theorem retained_fiber_convex {M Δ T : ℝ} {g i j : ℕ} {k a b c : ℤ}
    (hsign : (k:ℝ)*b < 0) (ha : retainedMode M Δ T g (i,j) k a) (hc : retainedMode M Δ T g (i,j) k c)
    (hab : a.natAbs ≤ b.natAbs) (hbc : b.natAbs ≤ c.natAbs) :
    retainedMode M Δ T g (i,j) k b := by
  have e₁ : |(a:ℝ)| ≤ |(b:ℝ)| := by simpa only [Nat.cast_natAbs,Int.cast_abs] using (show (a.natAbs:ℝ) ≤ b.natAbs by exact_mod_cast hab)
  have e₂ : |(b:ℝ)| ≤ |(c:ℝ)| := by simpa only [Nat.cast_natAbs,Int.cast_abs] using (show (b.natAbs:ℝ) ≤ c.natAbs by exact_mod_cast hbc)
  let R := (2:ℝ)^j
  have hn : 0 ≤ (g:ℝ)*R^2 := by positivity
  have e₁' : |(a:ℝ)| *g*R^2 ≤ |(b:ℝ)| *g*R^2 := by gcongr
  have e₂' : |(b:ℝ)| *g*R^2 ≤ |(c:ℝ)| *g*R^2 := by gcongr
  refine ⟨⟨ha.1.1.trans_le ?_,?_⟩,ha.2⟩
  · unfold boxOscillation
    exact max_le_max le_rfl (by gcongr)
  · rintro (wrong|upper|lower)
    · exact hsign.not_ge wrong
    · exact hc.1.2 (Or.inr (Or.inl (upper.trans e₂')))
    · apply ha.1.2;right;right
      change 18*|(a:ℝ)| *g*R^2 ≤ _
      change 18*|(b:ℝ)| *g*R^2 ≤ _ at lower
      nlinarith only [e₁',lower]

/-- A spectral rectangle bound on the true kernel suffices with sharp
stationary, modulation and longitudinal restrictions simultaneously. -/
theorem retained_rectangle_sieve (F : ℤ → ℤ → ℂ) (e f : ℤ → ℝ)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ j, 0 ≤ f j) {C : ℝ} (hC : 0 ≤ C)
    (D base : ℕ) (I J : Finset ℤ) (M Δ T : ℝ) (g i j : ℕ)
    (hs : ∀ k ∈ I, ∀ l ∈ J, (k:ℝ)*l < 0)
    (hr : ∀ l ∈ J, base ≤ l.natAbs ∧ l.natAbs < base+2^D)
    (H : ∀ U ⊆ I, ∀ V ⊆ J, ‖rectangleForm F U V‖ ≤ C*√(∑ k ∈ U,e k)*√(∑ l ∈ V,f l)) :
    ‖∑ k ∈ I,∑ l ∈ J, if @decide (retainedMode M Δ T g (i,j) k l) (Classical.propDecidable _) then F k l else 0‖ ≤
      2*(D+1:ℝ)*C*√(∑ k ∈ I,e k)*√(∑ l ∈ J,f l) := by
  classical
  simpa only [decide_eq_true_eq] using interval_sieve F Int.natAbs (retainedMode M Δ T g (i,j))
    e f he hf hC D base I J hr (fun k hk a _ b hb c _ ha hc e₁ e₂ =>
      retained_fiber_convex (hs k hk b hb) ha hc e₁ e₂) H
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 Filter
noncomputable section
open Classical

set_option maxHeartbeats 800000 in
def maskedArithmeticRectangle (W : ℝ → ℂ) (h g i j : ℕ) (M Δ T x : ℝ) (flip : Bool) (U B : Finset ℕ) : ℂ :=
  ∑ u ∈ U,∑ b ∈ B, if retainedMode M Δ T g (i,j) (orientedK flip u) (orientedL flip b) then
    frequencyCoeff flip u * ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      (radialWeight i a:ℂ)*modeAt W h g a (orientedK flip u) (orientedL flip b) ((2:ℝ)^j) x else 0

set_option maxHeartbeats 800000 in
def rectangleCost (C D R wt z τ Q K ε : ℝ) :=
  let Y := 8*z
  D*(R*wt/Real.sqrt (z/2))*((2+Real.log (2/τ))/Y*
    Real.sqrt (C*(Y^2+Q)*((Q+1)*Y)^ε)*Real.sqrt (C*(Y^2+K)*((K+1)*Y)^ε))

set_option maxHeartbeats 800000 in
theorem masked_arithmetic_bound {ν ε : ℝ} (hν : 0 < ν) (hν' : ν < 1/6)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (h : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
    g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) → M^(2/3:ℝ) ≤ Δ →
    x ∈ Icc (M/2) (4*M) → 1/2 ≤ H → 1/2 ≤ K →
    H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
    retainedMode M Δ (M^ν) g (i,j) k l →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (U B : Finset ℕ) (flip : Bool), (∀ u ∈ U,0 < u) → (∀ b ∈ B,0 < b) →
    (∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    let Q := ((h/g:ℕ):ℝ)*H
    let τ := 2*Real.pi*Real.sqrt (Q*K)/(2:ℝ)^i
    let z := Real.sqrt (x/(h:ℝ))*τ
    ‖maskedArithmeticRectangle W h g i j M Δ (M^ν) x flip U B‖ ≤
      2*((Nat.log 2 ⌊2*K⌋₊ + 1:ℕ)+1:ℝ)*rectangleCost C D (2^j) (windowBudget W x) z τ Q K ε *
      Real.sqrt (∑ u ∈ U,‖frequencyCoeff flip u‖^2)*Real.sqrt (B.card:ℝ) := by
  classical
  obtain ⟨C,D,hC,hD,HC⟩ := retained_arithmetic_rectangle hν hν' hε hε' h
  obtain ⟨N,hN,HD⟩ := stationary_sieve_domain hν hν' h
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [HC,HD,eventually_ge_atTop (1:ℝ)] with M main dom hM
  intro g i j k l Δ H K x hg hgrid hΔ hx hH hK uk ku bl lb hret W hW U B flip hu hb hU hB
  let Q := ((h/g:ℕ):ℝ)*H
  let τ := 2*Real.pi*Real.sqrt (Q*K)/(2:ℝ)^i
  let z := Real.sqrt (x/(h:ℝ))*τ
  let R := (2:ℝ)^j
  let cost := rectangleCost C D R (windowBudget W x) z τ Q K ε
  let F (u b : ℕ) := frequencyCoeff flip u*∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
    (radialWeight i a:ℂ)*modeAt W h g a (orientedK flip u) (orientedL flip b) R x
  let P (u b : ℕ) := retainedMode M Δ (M^ν) g (i,j) (orientedK flip u) (orientedL flip b)
  have hh := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hx0 : 0 < x := by linarith [hx.1]
  have hK0 : 0 < K := by linarith
  have hH0 : 0 < H := by linarith
  have dH := dom g i j k l Δ H K x hg hgrid hΔ hx.1 hH hK uk ku bl lb hret
  have hτ : 0 < τ := dH.1
  have small : 8*τ ≤ 1/100 := dH.2.1
  have hlog : 0 ≤ Real.log (2/τ) := Real.log_nonneg ((le_div_iff₀ hτ).mpr (by linarith))
  have hz : 0 < z := mul_pos (Real.sqrt_pos.mpr (div_pos hx0 (Nat.cast_pos.mpr hh))) hτ
  have hQ : 0 ≤ Q := by dsimp only [Q];positivity
  have hcost : 0 ≤ cost := by dsimp only [cost,rectangleCost,windowBudget,R];positivity
  have rect (A : Finset ℕ) (hA : A ⊆ U) (B' : Finset ℕ) (hB' : B' ⊆ B) :
      ‖rectangleForm F A B'‖ ≤ cost*Real.sqrt (∑ u ∈ A,‖frequencyCoeff flip u‖^2)*Real.sqrt (∑ _b ∈ B',(1:ℝ)) := by
    have out := main g i j k l Δ H K x hg hgrid hΔ hx hH hK uk ku bl lb hret W hW A B' flip
      (fun u h => hu _ (hA h)) (fun b h => hb _ (hB' h)) (fun u h => hU _ (hA h)) (fun b h => hB _ (hB' h))
    have eq : rectangleForm F A B'=arithmeticRectangle W h g i M R x flip A B' := by simp only [rectangleForm,arithmeticRectangle,F,Finset.mul_sum]
    rw [eq];apply out.trans_eq
    let Y := 8*z
    have pQ : 0 ≤ C*(Y^2+Q)*((Q+1)*Y)^ε := by dsimp only [Y];positivity
    have pK : 0 ≤ C*(Y^2+K)*((K+1)*Y)^ε := by dsimp only [Y];positivity
    change _ = rectangleCost C D R (windowBudget W x) z τ Q K ε*_*_
    dsimp only [rectangleCost]
    rw [Real.sqrt_mul pQ,Real.sqrt_mul pK];simp only [Finset.sum_const,nsmul_eq_mul,mul_one];ring
  have rank (b : ℕ) (h : b ∈ B) : 0 ≤ b ∧ b < 0+2^(Nat.log 2 ⌊2*K⌋₊+1) := by
    have upper : b ≤ ⌊2*K⌋₊ := Nat.le_floor (by linarith [(div_le_iff₀ hK0).mp (hB b h).2])
    exact ⟨Nat.zero_le _,by simpa only [zero_add] using upper.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) _)⟩
  have conv (u : ℕ) (hu' : u∈U) (a : ℕ) (_ : a∈B) (b : ℕ) (hb' : b∈B) (c : ℕ) (_ : c∈B)
      (pa : P u a) (pc : P u c) (e₁ : a ≤ b) (e₂ : b ≤ c) : P u b := by
    apply retained_fiber_convex (k:=orientedK flip u) (a:=orientedL flip a) (c:=orientedL flip c) _ pa pc
    · cases flip <;> simpa [orientedL] using e₁
    · cases flip <;> simpa [orientedL] using e₂
    · have up := hu u hu';have bp := hb b hb';cases flip <;> simp [orientedL,orientedK] <;> positivity
  have bound := interval_sieve F id P (fun u => ‖frequencyCoeff flip u‖^2) (fun _ => (1:ℝ))
    (fun _ => sq_nonneg _) (fun _ => zero_le_one) hcost (Nat.log 2 ⌊2*K⌋₊+1) 0 U B rank conv rect
  simpa only [maskedArithmeticRectangle,F,P,R,Finset.sum_const,nsmul_eq_mul,mul_one] using bound
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex
noncomputable section

theorem frequency_energy {H : ℝ} (hH : 0 < H) (U : Finset ℕ) (flip : Bool)
    (hb : ∀ u ∈ U,H ≤ (u:ℝ)) : ∑ u ∈ U,‖frequencyCoeff flip u‖^2 ≤ (U.card:ℝ)/(2*Real.pi*H)^2 := by
  have term (u : ℕ) (hu : u ∈ U) : ‖frequencyCoeff flip u‖^2 ≤ ((2*Real.pi*H)^2)⁻¹ := by
    have eq : ‖((orientedK flip u:ℤ):ℂ)‖ = (u:ℝ) := by cases flip <;> simp [orientedK]
    rw [frequencyCoeff,norm_inv,norm_mul,norm_mul,norm_mul,eq,Complex.norm_I,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,mul_one,inv_pow]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hb u hu) (by positivity)) 2
  exact (Finset.sum_le_sum term).trans_eq (by simp [div_eq_mul_inv])
end
end DiAdditiveResearch.Arithmetic
end
