import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.MarkSetup
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.CellPerron
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.PerronArith
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical Filter Complex
open KcShiftTII KcSec10 KcSec10.Bil
noncomputable section
set_option maxHeartbeats 8000000 in

theorem lemma94 (N : ℤ) (hN : N ≠ 0) (θ ζ ι ϱ δ C E d₁ γ₀ t₀ A A₁ A₂ B P : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hθ2 : θ < 1/2) (hθζ : θ < ζ) (hζh : 1/2 ≤ ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hθι : θ+ι < ϱ) (hϱ : ϱ < 1-θ) (hδ : 0 < δ) (hδ2 : δ ≤ 1/2)
    (hC : 0 < C) (hE : 0 < E) (hd : 0 ≤ d₁) (hγ : 0 ≤ γ₀) (hk : 1 ≤ k) (hP : 0 ≤ P)
    (hF : 0 < E+4*C-2*ζ) (ht : E+4*C-2*ζ < t₀) (hA : t₀+d₁+3 ≤ A)
    (ht2 : 2*t₀+ϱ < ι*k) (htd : t₀+d₁+ϱ < ι*k)
    (hB2 : 2 ≤ B) (hBbad : 12*(2*(k:ℝ)*ι+(E+d₁+3)+4*C+3*A+3) ≤ B)
    (hB3 : Transfer.g3Budget k ι d₁ γ₀ (E+d₁+1) C A ≤ B)
    (hBA11 : KcSec10.MW.BfunA11 k t₀ A d₁ ≤ B)
    (hA₁ : 2*A₁ = (E+d₁+3)+10*A+1+2*C+2)
    (hA₂ : 2*A₂ = (E+d₁+3)+10*A+1+A+4*C+4)
    (hBM : 600*(4*A₂+2*(k:ℝ)+3)/δ^3 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop,
      ∀ lam : ℕ → ℝ, KcThm26.Family H k lam B θ →
      (∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ H) →
      ∀ M₁ M₂ a b : ℕ, Ranges (H:ℝ) δ M₁ M₂ a b M₂ (2*M₂) → a ≤ b →
      ∀ x l : ℝ, (H:ℝ)^((3:ℝ)/4) ≤ l → l ≤ x → x ≤ H → |(N:ℝ)| ≤ x →
      x*(Real.log (H:ℝ))^(-γ₀-1) ≤ (M₁:ℝ)*M₂ →
      (Real.log (H:ℝ))^(-(2*d₁))*x ≤ min 1 (l/((M₁:ℝ)*M₂))*l →
      ∀ T : ℕ → ℝ × ℝ, Wide.Born.IsCells x l T →
      (∀ a, (N:ℝ) ≤ (T a).1) →
      ∀ u v : ℕ → ℝ, (∀ a, 0 < u a ∧ u a ≤ v a ∧ v a ≤ H) →
      ∀ β h c : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (H:ℝ)^C) →
      (∀ n, ¬ (M₂ < n ∧ n ≤ 2*M₂ ∧ Nat.Coprime n N.natAbs ∧
        (n=1 ∨ Real.exp (Real.log (H:ℝ)^ζ) < (n.minFac:ℝ))) → β n=0) →
      (∀ a, ‖h a‖ ≤ 1) → (∀ q, ‖c q‖ ≤ 1) →
      ∀ sc : ℝ, SigmaStarBd ⌊5*(H:ℝ)⌋₊ c sc →
      ‖(1/(KcThm26.Vmass H k lam:ℂ))*cutCellBilinear H N k lam (Ioc a b) (Ioc M₂ (2*M₂))
        (roughMu (H:ℝ) ζ) β h c T u v‖ ≤
      K*(nScales H k lam:ℝ)*(x*l)^((1:ℝ)/4)*Real.sqrt ((M₁:ℝ)*M₂)*
        (min 1 (l/((M₁:ℝ)*M₂)))^((1:ℝ)/4)*Real.log (H:ℝ)^(-E/2)*sc*
          Real.log (Real.log (H:ℝ)) + ((M₁:ℝ)*M₂)*Real.log (H:ℝ)^(-P) := by
  have hA0 : 0 < A := by linarith
  have hA10 : 0 ≤ A₁ := by linarith
  have hζ0 : 0 < ζ := by linarith
  have hη : KcShiftTII.IsBump KcThm26.bump0 := KcThm26.isBump_bump0
  have hψ : KcShiftTII.IsCutoff KcThm26.cutoff0 := KcThm26.isCutoff_cutoff0
  obtain ⟨Cq,hCq,hSq⟩ := prop92_square N hN θ ζ ι ϱ δ C E d₁ γ₀ t₀ A A₁ A₂ B k
    hθ hθ2 hθζ hζh hζ1 hι hθι hϱ hδ hδ2 hC hE hd hγ hk hF ht hA ht2 htd
    hB2 hBbad hB3 hBA11 hA₁ hA₂ hBM KcThm26.bump0 KcThm26.cutoff0 hη hψ
  let Z := 2*(C+P+2)+4
  have hZ : 4 ≤ Z := by unfold Z; linarith
  obtain ⟨L₀,hL₀⟩ := KcShiftTII.F.ev_bounds Z (C+P) δ θ ζ 0 (4*(k:ℝ)) (by linarith) hδ hθ hθζ
    (by linarith) (by positivity)
  obtain ⟨H₀,hH₀⟩ := KcSec10.Bil.lem1019_asym k θ C δ Z (by linarith) hδ
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let K := (Z+4)*(432*Real.sqrt Cq)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hSq, rough_tw_mstar N hN δ ζ A A₁ hδ hζ0 hζ1 hA0 hA10,
    hlog.eventually_ge_atTop L₀, eventually_ge_atTop H₀, eventually_ge_atTop (4:ℕ),
    hlog.eventually_ge_atTop (Real.exp 20), hlog.eventually_gt_atTop (N.natAbs:ℝ)]
    with H hsquare htwist hlarge hHL hH h20 hNL
  intro lam hFam hPow M₁ M₂ a b hRg hab x l hlH hlx hx hNx hX0 hdxx T hT hTN u v huv β h c hβ hβs hh hc sc hsc
  let y := (H:ℝ)
  let L := Real.log y
  let X := (M₁:ℝ)*M₂
  let μ := min 1 (l/X)
  let V := KcThm26.Vmass H k lam
  let T₀ := L^Z
  let ℓ := L+10
  let Λ := 2+Real.log (max 1 (T₀*ℓ))
  obtain ⟨hL98,_,hZlog,hθζ',heexp⟩ := hL₀ L hlarge
  obtain ⟨_,_,_,hsm,_,_⟩ := hH₀ H hHL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hH1 : 1 ≤ y := by change (1:ℝ) ≤ H; exact_mod_cast (by omega : 1 ≤ H)
  have hy0 : 0 < y := zero_lt_one.trans_le hH1
  have hHsm : 2*(k:ℝ)*L^θ ≤ L/4 := by
    have hm := mul_le_mul_of_nonneg_right (min_le_left (1/4:ℝ) (δ/2)) hL0.le
    exact hsm.trans (by linarith)
  obtain ⟨hAdm,hAdmF,hV,hAsmall,hAcap,hAY,hAset,hVeq⟩ :=
    mark_setup H N hN k lam B θ hH hB2 hθ2 h20 hFam hNL hPow hHsm
  have hV0 : 0 < V := by unfold V KcThm26.Vmass; exact prod_pos fun i _ => hV i
  have hVc : ‖(1:ℂ)/(V:ℂ)‖ = 1/V := by rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hV0]
  have hRg' := hRg
  obtain ⟨hM₁,hM₂,hXlo,hXhi,hMa,hb,_,_⟩ := hRg'
  have hM1 : (1:ℝ) ≤ M₁ := (Real.one_le_rpow hH1 hδ.le).trans hM₁
  have hM2 : (1:ℝ) ≤ M₂ := (Real.one_le_rpow hH1 hδ.le).trans hM₂
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM1
  have hXpos : 0 < X := by unfold X; positivity
  have hM₁hi : (M₁:ℝ) ≤ y := by
    have hm : (M₁:ℝ) ≤ X := le_mul_of_one_le_right (by positivity) hM2
    exact hm.trans hXhi
  have hNH : N.natAbs ≤ H := by
    have he : (N.natAbs:ℝ) = |(N:ℝ)| := by
      calc (N.natAbs:ℝ) = ((N.natAbs:ℤ):ℝ) := by simp
         _ = ((|N|:ℤ):ℝ) := congrArg (fun z:ℤ => (z:ℝ)) (Int.natCast_natAbs N)
         _ = _ := Int.cast_abs
    exact_mod_cast (he.trans_le hNx).trans hx
  have hprod : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc M₂ (2*M₂), m*n ≤ 4*H := by
    intro m hm n hn
    have hm2 := (mem_Ioc.mp hm).2.trans hb
    have hn2 := (mem_Ioc.mp hn).2
    have hX' : M₁*M₂ ≤ H := by exact_mod_cast hXhi
    exact (Nat.mul_le_mul hm2 hn2).trans (by nlinarith)
  have hlo : 0 < l := hT.1
  have hν : ∀ m, ‖roughMu y ζ m‖ ≤ 1 := roughMu_norm y ζ
  have hβs' : ∀ n, ¬ (M₂ < n ∧ n ≤ 2*M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ=0 ∨ n=1 ∨ Real.exp (L^ζ) < (n.minFac:ℝ))) → β n=0 :=
    fun n hn => hβs n (fun h => hn ⟨h.1,h.2.1,h.2.2.1,Or.inr h.2.2.2⟩)
  obtain ⟨hT4,hℓ0,hΛlog,hΛL⟩ := perron_logs hL98 hZ hZlog
  have hTH : T₀ ≤ y := by
    unfold T₀
    rw [Real.rpow_def_of_pos hL0,← Real.exp_log hy0]
    apply Real.exp_le_exp.mpr
    have hl0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    linarith
  have hcop : ∀ a' ∈ KcThm114.Aset H k lam, ∀ m, roughMu y ζ m ≠ 0 → Nat.Coprime m a' := by
    intro a' ha' m hm
    have ha'' : a' ∈ KcShiftTII.Aset y N k lam := hAset.symm ▸ ha'
    have hIn := (mem_filter.mp ha'').2
    unfold roughMu at hm
    split_ifs at hm with hr
    · rcases hr with rfl | hr
      · exact Nat.coprime_one_left _
      · refine KcShiftTII.F.coprime_of_rough hAdmF hIn (?_ : Real.exp (2*lam k) < (m.minFac:ℝ))
        apply (Real.exp_le_exp.mpr (show 2*lam k ≤ L^ζ by linarith [hFam.2.1])).trans_lt hr
    · exact absurd rfl hm
  let Q := (nScales H k lam:ℝ)*(432*Real.sqrt Cq*(x*l)^((1:ℝ)/4)*Real.sqrt X*μ^((1:ℝ)/4)*L^(-E/2)*sc)
  have hQ0 : 0 ≤ Q := by have := hsc.1; have := hlo.le.trans hlx; unfold Q; positivity
  have hmain : ∀ t : ℝ, |t| ≤ T₀ → ∀ g : ℕ → ℂ, (∀ a, ‖g a‖ ≤ 1) →
      ‖(1/(V:ℂ))*cellBilinear H N k lam (Ioc a b) (Ioc M₂ (2*M₂))
        (KcSec10.Cells.tw (roughMu y ζ) t) (KcSec10.Cells.tw β t) g c T‖ ≤ Q := by
    intro t ht g hg
    have hcoeff := roughTw_coeffs (x := y) (N := N) (a := a) (b := b) hL1 hC.le hβ hβs' t
    have htH := ht.trans hTH
    have hQeq : cellBilinear H N k lam (Ioc a b) (Ioc M₂ (2*M₂))
        (KcSec10.Cells.tw (roughMu y ζ) t) (KcSec10.Cells.tw β t) g c T =
        cellBilinear H N k lam (Ioc a b) (Ioc M₂ (2*M₂))
        (roughTw y ζ a b t) (KcSec10.Cells.tw β t) g c T := by
      unfold cellBilinear
      refine sum_congr rfl fun a _ => sum_congr rfl fun m hm => sum_congr rfl fun n _ => ?_
      rw [roughTw,if_pos (mem_Ioc.mp hm),KcSec10.Cells.tw]
    rw [hQeq]
    refine localized_bilinear H N k lam (Ioc a b) (Ioc M₂ (2*M₂)) (roughTw y ζ a b t)
      (KcSec10.Cells.tw β t) g c T hg hAdm hk hV hAcap hAsmall hAY hprod hNH x l X E d₁ Cq
      hlo hlx hNx hlH hXpos hCq hL0 hdxx (fun Y a _ => ⟨hTN a,(hT.2.2 a).2.2.1,(hT.2.2 a).2.2.2⟩) sc hsc ?_
    intro Y hY hne v' hv' hv1 hvL U hov
    have hne' : (KcShiftTII.AY y N k lam Y).Nonempty := by rw [hAY]; exact hne
    have hs' := hsquare lam hFam hPow M₁ M₂ a b M₂ (2*M₂) Y hRg hab (by omega) hY hne'
      (by
        have hy1 : (1:ℝ) ≤ Y := by exact_mod_cast hY
        have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM2 (by positivity : (0:ℝ)≤M₁)) (by positivity : (0:ℝ)≤Y)
        have hbb := mul_le_mul_of_nonneg_right hy1 hXpos.le
        have he := Real.add_one_le_exp L
        rw [Real.exp_log hy0] at he
        have hNN := hNx.trans hx
        -- strengthened analytic input needed here: use the lower product range and eventual size of H.
        have habs : |(N:ℝ)| = (N.natAbs:ℝ) := by
          calc |(N:ℝ)| = ((|N|:ℤ):ℝ) := Int.cast_abs.symm
            _ = ((N.natAbs:ℤ):ℝ) := congrArg (fun z:ℤ => (z:ℝ)) (Int.natCast_natAbs N).symm
            _ = _ := by simp
        rw [habs]
        exact hNL.le.trans (by
          have hp : Real.log y ≤ y^((3:ℝ)/4) := by
            rw [Real.rpow_def_of_pos hy0]
            have he := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log y*(3/4:ℝ) by positivity)
            nlinarith
          exact hp.trans (hXlo.trans (by dsimp [X] at hbb; nlinarith))))
      _ _ hcoeff (htwist M₁ a b hM₁ hM₁hi t htH) U T x l v' hx hX0 hT hv' hv1 hvL hov
    rwa [hVeq] at hs'
  have hlogs : ∀ a, Real.log ((⌊v a⌋₊:ℝ)+1/2) - Real.log ((⌈u a⌉₊:ℝ)-1/2) ≤ ℓ := by
    intro a
    have huv0 := (huv a).1.le.trans (huv a).2.1
    have hvH : (⌊v a⌋₊:ℝ) ≤ y := (Nat.floor_le huv0).trans (huv a).2.2
    have hlu : 1 ≤ ⌈u a⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv a).1).ne'
    have hlu' : (1:ℝ) ≤ ⌈u a⌉₊ := by exact_mod_cast hlu
    have h1 := Real.log_le_log (by positivity : 0 < (⌊v a⌋₊:ℝ)+1/2) (show (⌊v a⌋₊:ℝ)+1/2 ≤ 2*y by linarith)
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<1/2) (show (1:ℝ)/2 ≤ (⌈u a⌉₊:ℝ)-1/2 by linarith)
    rw [Real.log_mul (by norm_num) hy0.ne'] at h1
    rw [one_div,Real.log_inv] at h2
    have he := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    unfold ℓ L
    linarith
  have hper := cellPerron H N k lam M₁ M₂ a b hM₁1 hMa hb u v
    (fun a => ⟨(huv a).1,(huv a).2.1⟩) (roughMu y ζ) β h c T (1/(V:ℂ)) hν
    (L^C) (by positivity) hβ hh hc hcop T₀ ℓ Q hT4 hℓ0 hlogs hmain
  have hV_inv_sum := KcShiftTII.F.inv_V_sum_le (x := y) (N := N) hAdmF
  have hV_inv_card := KcShiftTII.F.inv_V_card_le (x := y) (N := N) hAdmF
  rw [hAset,hVeq,hVc] at hV_inv_sum hV_inv_card
  have hInvCard : (1/V)*(KcThm114.Aset H k lam).card ≤ Real.exp (4*(k:ℝ)*L^θ) :=
    hV_inv_card.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hFam.2.1 (by positivity)))
  have hMexp : (M₁:ℝ)*Real.exp (δ*L) ≤ X := by
    have hr : Real.exp (δ*L) = y^δ := by rw [Real.rpow_def_of_pos hy0,mul_comm]
    rw [hr]
    exact mul_le_mul_of_nonneg_left hM₂ (by positivity)
  have hΛ0 : 0 ≤ Λ := by
    have := Real.log_nonneg (le_max_left 1 (T₀*ℓ))
    unfold Λ
    linarith
  have herr := perron_error_bound (A := KcThm114.Aset H k lam) (V := 1/V) (X := X) (M := M₁)
    (L := L) (C := C) (Z := Z) (Λ := Λ) (P := P) (K := 4*(k:ℝ)*L^θ) (δ := δ)
    (by positivity) hXpos.le (by positivity) hL98 (by linarith) hΛ0 hΛL
    (by unfold Z; linarith) hV_inv_sum hInvCard hMexp heexp
  dsimp only at hper
  rw [hVc] at hper
  have hPf : 1+Real.log (max 1 (T₀*ℓ)) ≤ (Z+4)*Real.log L := by linarith
  refine hper.trans ((add_le_add (mul_le_mul_of_nonneg_right hPf hQ0) herr).trans_eq ?_)
  unfold Q K X μ L
  ring

end
end KcShift95.Bilinear
