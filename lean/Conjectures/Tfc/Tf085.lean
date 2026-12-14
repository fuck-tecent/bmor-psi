import Conjectures.Tfc.Tf042
import Conjectures.Tfc.Tf082SmoothTests.Maximizer
import Conjectures.Tfc.Tf085.BubbleLimit
import Conjectures.Tfc.Tf085.SecantAndNonvanish
import Conjectures.Tfc.Tf085.KernelRigidity

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

theorem Conjectures.Tfc.Tf085 : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3);
    let σ := 4*Real.pi;
    let ψ := fun x : ℝ => deriv Real.Gamma x / Real.Gamma x;
    let κ := -(ψ (3/2)+ψ 1)/2-Real.log 2;
    let W := fun x : X => 1+Real.log (2+‖x‖);
    let H := fun (f : X → ℝ) => ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(3:ℝ))*(∫ x : X, (f (x+z)-f x)^2)) else 0;
    let area := fun (f : X → ℝ) => ∫ x : X, (f x)^2;
    let Ent := fun (f : X → ℝ) => ∫ x : X, (f x)^2*Real.log (f x);
    let M := fun (f : X → ℝ) => ∫ x : X, (f x*Real.log (f x))^2;
    let J := fun (f : X → ℝ) => κ*area f-(H f).toReal/(2*σ) +
      (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(3:ℝ))*(∫ x : X, f x*f (x+z)) else 0)/σ;
    let A := fun (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      H f≠⊤ ∧ MeasureTheory.Integrable (fun x => W x*(f x)^2) MeasureTheory.volume ∧ area f=1 ∧ Ent f=0 ∧
      MeasureTheory.Integrable (fun x => (f x*Real.log (f x))^2) MeasureTheory.volume;
    let F := fun (s : ℝ) (f : X → ℝ) => J f-s*M f/2;
    let S := fun (s : ℝ) => sSup {a : ℝ | ∃ f, A f ∧ a=F s f};
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let G := fun (s : ℝ) (f : X → ℝ) => A f ∧ centered f ∧ (∀ g, A g → F s g ≤ F s f);
    let R := ((MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal)^(-(1:ℝ)/3);
    let B := fun x : X => if ‖x‖<R then (1:ℝ) else 0;
    let K := fun x : X => κ+Real.log (R^2-‖x‖^2)/2;
    let Q := fun x : X => B x*(K x-J B);
    let c := area Q;
    let vol := fun (E : Set X) => (MeasureTheory.volume E).toReal;
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    ∃ b : ℝ, 0 < b ∧ ∀ s : ℝ, 0 < s → s < b → ∀ f g, G s f → G s g → f =ᵐ[MeasureTheory.volume] g) := by
  classical
  intro X σ ψ κ W H area Ent M J A F S centered G R B K Q c vol tend strong
  by_contra hneg
  have hstep : ∀ j : ℕ, ∃ s : ℝ, ∃ f g : X → ℝ,
      0 < s ∧ s < 1 / ((j : ℝ) + 1) ∧ G s f ∧ G s g ∧ ¬ (f =ᵐ[volume] g) := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    by_contra hno
    apply hneg
    refine ⟨1 / ((j : ℝ) + 1), hj, ?_⟩
    intro s hs hsb f g hf hg
    by_contra hne
    exact hno ⟨s, f, g, hs, hsb, hf, hg, hne⟩
  choose s f g hs_pos hs_lt hf_G hg_G hne using hstep
  have hs_tend : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun j => (hs_pos j).le) (fun j => (hs_lt j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hκ_eq : κ = TF085.kappa3 := rfl
  have hf_val : ∀ j, TF082.valid (f j) := fun j => (hf_G j).1
  have hg_val : ∀ j, TF082.valid (g j) := fun j => (hg_G j).1
  have hf_cen : ∀ j, TF082.centered (f j) := fun j => (hf_G j).2.1
  have hg_cen : ∀ j, TF082.centered (g j) := fun j => (hg_G j).2.1
  have hf_max : ∀ j u, TF082.valid u →
      TF082.J TF085.kappa3 u - s j * TF082.M u / 2 ≤
        TF082.J TF085.kappa3 (f j) - s j * TF082.M (f j) / 2 :=
    fun j u hu => (hf_G j).2.2 u hu
  have hg_max : ∀ j u, TF082.valid u →
      TF082.J TF085.kappa3 u - s j * TF082.M u / 2 ≤
        TF082.J TF085.kappa3 (g j) - s j * TF082.M (g j) / 2 :=
    fun j u hu => (hg_G j).2.2 u hu
  obtain ⟨-, hS_tend, -, hf_l2, hf_log⟩ :=
    TF085.bubble_convergence hs_pos hs_tend hf_val hf_cen hf_max
  obtain ⟨-, -, -, hg_l2, hg_log⟩ :=
    TF085.bubble_convergence hs_pos hs_tend hg_val hg_cen hg_max
  let Zsq : ℕ → ℝ := fun j => ∫ x : X, (f j x - g j x) ^ 2
  have hZsq_pos : ∀ j, 0 < Zsq j := fun j => by
    have hmem : MemLp (fun x : X => f j x - g j x) 2 volume :=
      (hf_val j).mem.sub (hg_val j).mem
    have hint : Integrable (fun x : X => (f j x - g j x) ^ 2) volume := hmem.integrable_sq
    have hnn : 0 ≤ Zsq j := integral_nonneg fun _ => sq_nonneg _
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      apply hne j
      have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp h0.symm
      filter_upwards [hzero] with x hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    · exact hpos
  let Z : ℕ → ℝ := fun j => Real.sqrt (Zsq j)
  have hZ_pos : ∀ j, 0 < Z j := fun j => Real.sqrt_pos.mpr (hZsq_pos j)
  let d : ℕ → X → ℝ := fun j x => (f j x - g j x) / Z j
  have hd_mem : ∀ j, MemLp (d j) 2 volume := fun j => by
    have heq : d j = fun x : X => (Z j)⁻¹ * (f j x - g j x) := funext fun x => div_eq_inv_mul _ _
    rw [heq]
    exact ((hf_val j).mem.sub (hg_val j).mem).const_mul (Z j)⁻¹
  have hd_mass : ∀ j, TfcTf000.massL2 (d j) = 1 := fun j => by
    unfold TfcTf000.massL2 TfcTf000.lebesgue
    have hrew : (fun x : X => |d j x| ^ (2 : ℕ)) =
        fun x : X => (Z j ^ 2)⁻¹ * (f j x - g j x) ^ 2 := by
      funext x
      dsimp only [d]
      rw [sq_abs, div_pow, div_eq_inv_mul]
    rw [hrew, integral_const_mul]
    have hsq : Z j ^ 2 = Zsq j := Real.sq_sqrt (hZsq_pos j).le
    rw [hsq]
    exact inv_mul_cancel₀ (hZsq_pos j).ne'
  obtain ⟨φ, hφ, v, hv_mem, hv_weak⟩ := Dot042.weak_extract hd_mem hd_mass
  have hφ_top : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hne0 : ¬ (v =ᵐ[volume] (fun _ => 0)) :=
    TF085.diff_nonvanish rfl
      (fun j => hs_pos (φ j)) (hs_tend.comp hφ_top)
      (fun j => hf_val (φ j)) (fun j => hg_val (φ j))
      (fun j => hf_cen (φ j)) (fun j => hg_cen (φ j))
      (fun j u hu => hf_max (φ j) u hu) (fun j u hu => hg_max (φ j) u hu)
      (hS_tend.comp hφ_top) (hf_l2.comp hφ_top) (hg_l2.comp hφ_top)
      (fun j => hZ_pos (φ j)) (fun _ _ => rfl) (fun j => hd_mass (φ j))
      hv_mem hv_weak (fun u hu hnn hA hM => TF085.log_hls_general hu hnn hA hM)
  have heq0 : v =ᵐ[volume] (fun _ => 0) :=
    TF085.limit_eq_zero rfl
      (fun j => hs_pos (φ j)) (hs_tend.comp hφ_top)
      (fun j => hf_val (φ j)) (fun j => hg_val (φ j))
      (fun j => hf_cen (φ j)) (fun j => hg_cen (φ j))
      (fun j u hu => hf_max (φ j) u hu) (fun j u hu => hg_max (φ j) u hu)
      (hS_tend.comp hφ_top) (hf_l2.comp hφ_top) (hg_l2.comp hφ_top)
      (hf_log.comp hφ_top) (hg_log.comp hφ_top)
      (fun j => hZ_pos (φ j)) (fun _ _ => rfl) (fun j => hd_mass (φ j))
      hv_mem hv_weak
  exact hne0 heq0
