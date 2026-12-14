import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallHyperbola
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallScale
open Filter Finset
namespace ChenMoving

theorem small_conductors_of_bv {A B η V:ℝ}
    (hA:0<A) (hB:0≤B) (hη:0<η) (hV:0<V)
    (bv : ∀ A:ℝ, 0<A → ∃ C:ℝ,0<C ∧ ∀ᶠ U:ℕ in atTop,∀ (X t L K R:ℕ),
    1≤t → 1≤X → L≤U → R≤⌊(U:ℝ)^(1/4:ℝ)⌋₊ →
    ∀ G : (r:ℕ)→DirichletCharacter ℂ r→ℕ→ℂ,
    (∀ r ψ m,m∈Icc 1 K → ‖G r ψ m‖≤1) →
    ∑ r∈Icc 1 R,smallPairMass X t L U K r (G r) ≤ (K:ℝ)*
      (2*(R:ℝ)*(C*(U:ℝ)*(Real.log (U:ℝ))^(-A))+
        (R:ℝ)*(Real.log ((t*X:ℕ):ℝ)/Real.log 2))) :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ X:ℕ in atTop, ∀ (t L U K R:ℕ), 1≤t → t≤X → L≤U →
      (X:ℝ)^η≤(U:ℝ) → (K:ℝ)*(U:ℝ)≤V*(X:ℝ) → (R:ℝ)≤(Real.log (X:ℝ))^B →
      ∀ G : (r:ℕ)→DirichletCharacter ℂ r→ℕ→ℂ,
        (∀ r ψ m,m∈Icc 1 K → ‖G r ψ m‖≤1) →
        ∑ r∈Icc 1 R,smallPairMass X t L U K r (G r) ≤ C*(X:ℝ)*(Real.log (X:ℝ))^(-A) := by
  obtain ⟨C,hC,hbv⟩:=bv (A+B) (by linarith)
  obtain ⟨U₀,hU₀⟩:=eventually_atTop.mp hbv
  obtain ⟨C',hC',hs⟩:=small_scale_budget hA hB hη hC hV
  refine ⟨C',hC',?_⟩
  have hcut := (isLittleO_log_rpow_rpow_atTop B (show 0<η/4 by positivity)).bound zero_lt_one
  have grow := (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,tendsto_natCast_atTop_atTop.eventually hcut,
    grow.eventually_ge_atTop (U₀:ℝ),eventually_ge_atTop (2:ℕ)] with X hscale hsmall hlong hX
  intro t L U K R ht htX hLU hU hvol hR G hg
  have hx : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hu0:U₀≤U := by exact_mod_cast (show (U₀:ℝ)≤U from hlong.trans hU)
  have hpow:(Real.log (X:ℝ))^B≤(X:ℝ)^(η/4) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg X) B),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),one_mul] using hsmall
  have hRcut:R≤⌊(U:ℝ)^(1/4:ℝ)⌋₊ := by
    apply Nat.le_floor
    apply (hR.trans hpow).trans
    rw [show η/4=η*(1/4) by ring,Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hU (by norm_num)
  have htpos:0<(t:ℝ) := by exact_mod_cast ht
  have htx:Real.log ((t*X:ℕ):ℝ)/Real.log 2≤2*Real.log (X:ℝ)/Real.log 2 := by
    rw [Nat.cast_mul,Real.log_mul htpos.ne' hx.ne']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have htlog := Real.log_le_log htpos (by exact_mod_cast htX : (t:ℝ)≤X)
    linarith
  apply (hU₀ U hu0 X t L K R ht (by omega) hLU hRcut G hg).trans
  exact hscale U K R _ hU (Nat.cast_nonneg _) hvol (Nat.cast_nonneg _) hR htx

end ChenMoving
