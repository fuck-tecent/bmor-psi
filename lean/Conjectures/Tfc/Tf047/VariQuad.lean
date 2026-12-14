import Conjectures.Tfc.Tf047.VariMeas
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

theorem State.quad (a : State s C) (i : ℕ) (B : Set (Space N)) (hB : IsCompact (closure B))
    (h : MeasurableSet B) (d : ℝ) :
    let u := B.indicator (fun _ => (1:ℝ))
    let f := fun x => a.ρ i x + d * u x
    (∫ z, epair (s.α i) f f z ∂volume.prod volume) =
      C i + 2*d*(C i * ∫ x in B, g (2/p) (s.n i) (s.θ i) (a.ρ i x)) +
      d^2*(∫ z, epair (s.α i) u u z ∂volume.prod volume) := by
  intro u f
  let H := epair (s.α i) u (a.ρ i)
  obtain ⟨im,iu⟩ := a.localInt i B hB h
  have im' : Integrable H (volume.prod volume) := im
  have iz : Integrable (fun z : Space N × Space N => H z.swap) (volume.prod volume) := im'.swap
  have he : (∫ z, H z ∂volume.prod volume) = C i * ∫ x in B, g (2/p) (s.n i) (s.θ i) (a.ρ i x) := by
    rw [integral_prod _ im',←integral_indicator h,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hh : (∫ y, H (x,y)) = u x * (∫ y, rieszKernel N (s.α i) (x-y) * a.ρ i y) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold H epair
      dsimp only
      ring
    rw [hh,a.eq]
    by_cases hx : x ∈ B <;> simp [u,hx]
  have h₁ : Integrable (fun z => H z + H z.swap) (volume.prod volume) := im'.add iz
  have h₂ : Integrable (fun z => epair (s.α i) (a.ρ i) (a.ρ i) z +
      d * (H z + H z.swap)) (volume.prod volume) := (a.selfInt i).add (h₁.const_mul _)
  calc
    _ = ∫ z, (epair (s.α i) (a.ρ i) (a.ρ i) z + d * (H z + H z.swap)) +
        d^2 * epair (s.α i) u u z ∂volume.prod volume := by
      apply integral_congr_ae
      filter_upwards with z
      have hv : rieszKernel N (s.α i) (z.2-z.1) = rieszKernel N (s.α i) (z.1-z.2) := by
        rw [←neg_sub]
        simp only [rieszKernel,rieszKernelWithOrigin,neg_eq_zero,norm_neg]
      simp only [f,H,epair,Prod.fst_swap,Prod.snd_swap,hv]
      ring
    _ = _ := by
      rw [integral_add h₂ (iu.const_mul _),integral_add (a.selfInt i) (h₁.const_mul _),
        integral_const_mul,integral_const_mul,integral_add im' iz,integral_prod_swap H,
        he,epair_self a i (a.selfInt i)]
      ring

theorem vari_price {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ a+b) (hk' : a+b ≤ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A^a*B^b ≤ 1+(a*(A-1)+b*(B-1))+(a*(A-1)+b*(B-1))^2 := by
  let k := a+b
  let y := (a/2*A+b/2*B)/(k/2)
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hy : 0 ≤ y := by unfold y; positivity
  have he : a*(A-1)+b*(B-1) = k*(y-1) := by
    unfold y
    field_simp
    unfold k
    ring
  refine (entropy_amgm ha hb hk0 rfl hA hB).trans ((power_support hk hk' hy).trans ?_)
  rw [he]
  change y+(k-1)*y*(y-1) ≤ 1+k*(y-1)+(k*(y-1))^2
  have h1 : k-1 ≤ k^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (y-1))]

end TF47
