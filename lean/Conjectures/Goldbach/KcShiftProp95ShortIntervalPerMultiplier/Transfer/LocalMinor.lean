import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Facts
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Normalized
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.FamilyBridge
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.SDSum
namespace KcShift95.Transfer
open scoped BigOperators
open Classical Finset Filter
open KcShiftTII KcShiftTII.C2Red
noncomputable section

set_option maxHeartbeats 9000000 in
theorem local_minor_sum (N : ℤ) (hN : N ≠ 0) (θ ζ ι ϱ δ C E d₁ γ₀ t A B : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hθ2 : θ < 1/2) (hθζ : θ < ζ) (hζh : 1/2 ≤ ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hθι : θ+ι < ϱ) (hϱ : ϱ < 1-θ) (hδ : 0 < δ) (hδ2 : δ ≤ 1/2)
    (hC : 0 < C) (hE : 0 < E) (hd : 0 ≤ d₁) (hγ : 0 ≤ γ₀) (hk : 1 ≤ k)
    (hF : 0 < E+4*C-2*ζ) (ht : E+4*C-2*ζ < t) (hA : t+d₁+3 ≤ A)
    (ht2 : 2*t+ϱ < ι*k) (htd : t+d₁+ϱ < ι*k)
    (hB2 : 2 ≤ B) (hBbad : 12*(2*(k:ℝ)*ι+(E+d₁+1)+4*C+3*A+3) ≤ B)
    (hB3 : g3Budget k ι d₁ γ₀ (E+d₁+1) C A ≤ B)
    (hBA11 : KcSec10.MW.BfunA11 k t A d₁ ≤ B)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (hψ : IsCutoff ψ) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ᶠ H : ℕ in atTop,
    ∀ lam : ℕ → ℝ, KcThm26.Family H k lam B θ →
      (∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ H) →
    ∀ M N₀ a b c e Y : ℕ, Ranges (H:ℝ) δ M N₀ a b c e →
      a ≤ b → c ≤ e → 1 ≤ Y → (AY (H:ℝ) N k lam Y).Nonempty →
      |(N:ℝ)| ≤ (Y:ℝ)*M*N₀ →
    ∀ α β : ℕ → ℂ, Coeffs (H:ℝ) N C ζ ζ a b c e α β →
    ∀ U : Finset ℕ, ∀ T : ℕ → ℝ × ℝ, ∀ xmax l v : ℝ,
      xmax*(Real.log (H:ℝ))^(-γ₀-1) ≤ (M:ℝ)*N₀ →
      Wide.Born.IsCells xmax l T → 0 < v → v ≤ 1 →
      (Real.log (H:ℝ))^(-(2*d₁)) ≤ v*min 1 (l/((M:ℝ)*N₀)) →
      (∀ b' ∈ U, b' ∈ KcThm26.AY H k lam Y → Wide.Born.nuY H (N:ℝ) k lam T Y b' ≤ v) →
    ‖∑ r ∈ DyadicR (H:ℝ) ι lam Y, ((Vmass (H:ℝ) N k lam^2/((2^r:ℕ):ℝ):ℝ):ℂ)*
      KcShift95.Reduction.pairTDw (H:ℝ) N k lam η ψ A ζ ι (KcSec10.W.cellTW U T)
        M N₀ a b c e Y α β (2^r)‖ ≤
      Cs*Vmass (H:ℝ) N k lam^2*((M:ℝ)*N₀)*(Y:ℝ)*
        (Real.log (H:ℝ))^(-E)*Real.sqrt (v*min 1 (l/((M:ℝ)*N₀))) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  have hϱ1 : ϱ < 1 := by linarith
  have hζ0 : 0 < ζ := by linarith
  have hθι1 : θ+ι < 1 := by linarith
  let Er := E+d₁+1
  let K' := g3CutExp k ι d₁ γ₀
  let Cμ := g3Cμ k
  let CZ := g3CZ k
  have hK' : 0 ≤ K' := by
    unfold K' g3CutExp KcSec10.Cells.K0of
    have hki : 0 ≤ (k:ℝ)*ι := by positivity
    linarith
  have hCμ : 0 ≤ Cμ := by unfold Cμ g3Cμ; positivity
  have hCZ : 0 ≤ CZ := by unfold CZ g3CZ; positivity
  have hEr : 0 < Er := by unfold Er; linarith
  obtain ⟨xb,hxb,hbg⟩ := KcShift95.Reduction.bad_rows_fixed θ ζ ι ϱ δ C Er A B k
    hθ hθ2 hθζ hζh hι hθι hϱ1 hδ hδ2 hC hEr hA0 hk hB2 hBbad η ψ hη hψ N hN
  obtain ⟨He,hHe,hbe⟩ := ext_rows_transfer N hN θ ι ϱ δ A C Er B K' Cμ CZ k η ψ
    hθ hθ2 hι hθι hϱ1 hA0 hk hC hEr hB2 hK' hCμ hCZ hη hψ hδ hδ2
  obtain ⟨C₂,C₄,hC₂,hC₄,Hm,hHm,hmom⟩ := moments_localized N θ ι ϱ δ (E+4*C-2*ζ) t A d₁ γ₀ B k
    hθ hθ2 hι hθι hϱ hδ hδ2 hF ht hd hγ hA hk ht2 htd η ψ hη hψ hB2 hBA11
  obtain ⟨Csd,hCsd,xs,hxs,hsd⟩ := sdSum θ ι ϱ B k hθ hθ2 hι hθι hϱ hB2 hk N hN
  obtain ⟨L₀,hL₀,hLL⟩ := KcThm26.MinRed.L_large (θ₂ := θ) (ζ := ζ) (ι := ι) (δ := δ) (ηc := 1)
    hθ (by linarith) hθζ hθι1 hδ one_pos hk
  obtain ⟨L₁,hL₁,hZZ⟩ := KcSec10.P1017.ev_mul_rpow_le_exp CZ K' θ hK' hθ
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h26ev := hlog.eventually (KcShiftTII.C2Red.ev_rpow' (26 / δ) ζ 1 hζ1)
  have hNXev := hlog.eventually ((tendsto_rpow_atTop hζ0).eventually_gt_atTop ((N.natAbs:ℝ)+1))
  let Cs := (1+(63720*Cμ+1))+specConst k ϱ C₂ C₄*Csd
  have hCs : 0 < Cs := by unfold Cs specConst; positivity
  refine ⟨Cs,hCs,?_⟩
  filter_upwards [eventually_ge_atTop He,eventually_ge_atTop Hm,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop xb,tendsto_natCast_atTop_atTop.eventually_ge_atTop xs,
    hlog.eventually_ge_atTop L₀,hlog.eventually_ge_atTop L₁,hlog.eventually_gt_atTop (N.natAbs:ℝ),
    h26ev,hNXev]
    with H hHeH hHmH hxbH hxsH hL0H hL1H hNL h26' hNX
  intro lam hFam hf2 M N₀ a b c e Y hRg hab hce hY hAY hNY α β hCo U T xmax l v hX hcell hv hv1 hvL hov
  let L := Real.log (H:ℝ)
  let J := Jpar (H:ℝ) ι
  let R := Rpar (H:ℝ) ϱ
  let Dy := DyadicR (H:ℝ) ι lam Y
  let u := Real.sqrt (v*min 1 (l/((M:ℝ)*N₀)))
  let mass := Vmass (H:ℝ) N k lam^2*((M:ℝ)*N₀)*(Y:ℝ)
  have hH : 4 ≤ H := hHe.trans hHeH
  obtain ⟨h20,h2θ,hθζ',_,hdy,_,_,_⟩ := hLL L hL0H
  have hL1 : 1 < L := by have := Real.add_one_le_exp (20:ℝ); linarith
  obtain ⟨hu,hud⟩ := sqrthyp L d₁ _ (by linarith) hvL
  have hZF := hZZ L hL1H
  have h13 : 13*(k:ℝ)*L^(θ+ι) ≤ L := by
    have hnon : 0 ≤ (k:ℝ)*L^(θ+ι) := by positivity
    linarith
  have h26 : 26*L^ζ ≤ δ*L := by
    have hh : 26/δ*L^ζ ≤ L^((1:ℝ)) := h26'
    rw [Real.rpow_one] at hh
    have ht := mul_le_mul_of_nonneg_left hh hδ.le
    calc 26*L^ζ = δ*(26/δ*L^ζ) := by field_simp
         _ ≤ _ := ht
  have hNLζ : (N.natAbs:ℝ) < Real.exp (L^ζ) := by
    have hh : (N.natAbs:ℝ)+1 < L^ζ := hNX
    linarith [Real.add_one_le_exp (L^ζ)]
  have h29 : 2*L^θ < L^ζ := by
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_right hk1 (Real.rpow_nonneg (by linarith : 0 ≤ L) θ)
    linarith
  have hkL : 2 ≤ (k:ℝ)*L^θ := by
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact h2θ.trans (le_mul_of_one_le_left (by positivity) hk1)
  have hFamS : Family (H:ℝ) k lam B θ := hFam
  obtain ⟨hlog4,hcard,hRθ⟩ := dyadic_log_bounds hFamS hB0 hL1 hθ hι hθι hk hY hAY hkL h13
  have hRϱ := two_Rpar_ge (H:ℝ) ϱ hϱ0.le hL1.le
  obtain ⟨hMarks,hCop,hLam0,hLamHi⟩ := mark_legacy H N k lam B θ hN hH h20 hB2 hθ2 hFam hf2 hNL
  have hLam := sum_mark_bound k lam L θ ι hL1.le hι.le hLamHi h13
  obtain ⟨hM,hN₀,hXlo,hXhi,hMa,hb,hMc,he⟩ := hRg
  have hM1 : 1 ≤ M := by
    have hH1 : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
    exact_mod_cast (Real.one_le_rpow hH1 hδ.le).trans hM
  have hMN : M*N₀ ≤ 4*H := by
    have hMN' : M*N₀ ≤ H := by exact_mod_cast hXhi
    omega
  let P := fun r : ℕ => cellPrm H N k lam θ ι ϱ δ A η ψ M N₀ Y (2^r) U T d₁ γ₀
  have hSame : ∀ r, SameMarks (P r) := fun _ => hMarks
  have hbase : ∀ r, blockBase (P r) = mass := by
    intro r
    unfold blockBase mass
    rw [mass_eq (P r) (hSame r)]
    rfl
  have hset : (KcThm26.AY H k lam Y).Nonempty := by
    change (A_Y (P 0)).Nonempty
    rw [population_eq (P 0) (hSame 0)]
    exact hAY
  have hMR : ∀ r ∈ Dy, MinorRanges (H:ℝ) δ N k lam J M N₀ Y (2^r) := by
    intro r hr
    obtain ⟨hm,hl⟩ := mem_filter.mp hr
    have hh : r ≤ Nat.log 2 ((4*Y)^(2*J)) := Nat.lt_succ_iff.mp (mem_range.mp hm)
    refine ⟨hM,hN₀,hXlo,hXhi,hY,hAY,Nat.one_le_two_pow,hl,?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hh).trans (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4*Y ≠ 0)))
  have halls := hsd (H:ℝ) hxsH lam hFamS Y M b hY hAY hM1 hb
  let s := fun r => scaleMass (P r) b ^ (1-1/(2*(RR (P r):ℝ)))
  have hsum : ∑ r ∈ Dy,s r ≤ Csd := by
    unfold s
    simp only [scaleMass_eq _ (hSame _),R_eq]
    exact halls
  have hbad : ∀ r ∈ Dy, ‖weightedBlock (P r) ζ a b c e α β-weightedGood (P r) ζ a b c e α β‖ ≤
      (1+(63720*Cμ+1))*mass*L^(-(E+d₁+1)) := by
    intro r hr
    have hh := hMR r hr
    obtain ⟨hp,hext⟩ := hyp_cellPrm H N k lam θ ι ϱ δ A C Er B η ψ M N₀ Y (2^r) U T d₁ γ₀
      hN hθ hθ2 hι hθι hϱ hδ hδ2 hA0 hk hη hψ hH h20 hB2 hFam hCop
      hM hN₀ hMN hY hNY hset hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2 hd hγ hB3 hZF
    have hHpos : 0 < (P r).H := (by decide : 0 < 4).trans_le hH
    have hprod : ∀ I n, isProdOn (P r) I n → n ≤ H := products_fit (P r) hLam0 hLam hHpos
    have he' := normalized_rows (P r) hp (hSame r) hprod rfl rfl hψ.2.2.2.1 hCo
      (hbg (H:ℝ) hxbH lam hFamS M N₀ a b c e Y (2^r) hh hMa hab hb hMc hce he)
      (hbe (P r) rfl rfl rfl rfl rfl rfl rfl rfl rfl hp hHeH (hSame r) hFamS hext)
    rw [hbase r] at he'
    exact he'
  have hspec : ∀ r ∈ Dy, ‖weightedGood (P r) ζ a b c e α β‖ ≤
      specConst k ϱ C₂ C₄*mass*(L^(-E)*u)*s r := by
    intro r hr
    have hh := hMR r hr
    obtain ⟨hp,hext⟩ := hyp_cellPrm H N k lam θ ι ϱ δ A C Er B η ψ M N₀ Y (2^r) U T d₁ γ₀
      hN hθ hθ2 hι hθι hϱ hδ hδ2 hA0 hk hη hψ hH h20 hB2 hFam hCop
      hM hN₀ hMN hY hNY hset hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2 hd hγ hB3 hZF
    obtain ⟨hTr,hMd⟩ := hmom (P r) rfl rfl rfl rfl rfl rfl rfl rfl rfl hp hHmH le_rfl le_rfl
      hFam xmax l v hX hcell hv hv1 hvL hov (fun _ _ => Iff.rfl)
    have hEζ : E+4*C-ζ-ζ = E+4*C-2*ζ := by ring
    have hs' := scale_actual (P r) hp hζ0 hζ1 (Or.inr rfl) hψ.2.2.2.1 hB0 hFam h29 h26 hNLζ hMa hb hMc he hCo
      hlog4 hRθ hRϱ hu hud hC₂.le hC₄.le (by rwa [hEζ]) (by rw [hEζ]; exact hMd)
    refine hs'.trans_eq ?_
    rw [← hbase r]
    change _ = specConst (P r).k (P r).ϱ C₂ C₄ * blockBase (P r) *
      ((Lg (P r))^(-E)*u) * scaleMass (P r) b ^ (1-1/(2*(RR (P r):ℝ)))
    unfold specConst blockBase
    change _ = _ * (_ * _ * _) * (_ * Real.sqrt _) * _
    ring
  have hmass : 0 ≤ mass := by unfold mass; positivity
  have hfin := KcShift95.Reduction.minor_scale_sum hL1.le hud hmass (by positivity : 0 ≤ 1+(63720*Cμ+1))
    (by unfold specConst; positivity : 0 ≤ specConst k ϱ C₂ C₄) hcard hbad hspec hsum
  have hw : ∀ r, weightedBlock (P r) ζ a b c e α β =
      ((Vmass (H:ℝ) N k lam^2/((2^r:ℕ):ℝ):ℝ):ℂ)*
        KcShift95.Reduction.pairTDw (H:ℝ) N k lam η ψ A ζ ι (KcSec10.W.cellTW U T)
          M N₀ a b c e Y α β (2^r) := fun r => weightedBlock_eq _ (hSame r) _ _ _ _ _ _ _
  simp only [hw] at hfin
  exact hfin.trans_eq (by dsimp only [Cs,mass,L,u]; ring)
end
end KcShift95.Transfer
