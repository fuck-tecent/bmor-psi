import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainAnalytic
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Parity
open scoped Topology Classical
open Complex Filter
open GouMainAnalytic
namespace GouRatiosInput
noncomputable section

def Zratio (q:ℕ) (a b s t:ℂ) : ℂ :=
  Z q (a+b)*Z q (s+t)/(Z q (a+t)*Z q (b+s))*GouEulerStrip.A q a b s t

def raw (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  ((P q).card:ℂ)*Zratio q a b s t+H q a b*Zratio q (1-b) (1-a) s t

def box (q:ℕ) (η:ℝ) (a b s t:ℂ) : Prop :=
  a.re=1/2 ∧ b.re=1/2 ∧ s.re=1/2+η ∧ t.re=1/2+η ∧
  max (max |a.im| |b.im|) (max |s.im| |t.im|)≤100*Real.log (2*(q:ℝ))

def mainValue (q:ℕ) [NeZero q] (a b s t V:ℂ) : Prop :=
  if a+b=1 then Tendsto (fun z:ℂ=>raw q z b s t) (nhdsWithin a {a}ᶜ) (nhds V)
  else V=raw q a b s t

def RC (ω:ℝ) : Prop :=
  ∃ η₀:ℝ, 0<η₀ ∧ ∃ B:ℝ, 0≤B ∧ ∀ η:ℝ, 0<η → η<η₀ →
  ∀ ε:ℝ, 0<ε → ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 1<q → ∀ a b s t:ℂ,
    box q η a b s t → ∃ V:ℂ, mainValue q a b s t V ∧
    ‖GouParityRecovery.ratio q a b s t-V‖≤C*(q:ℝ)^(1-ω+ε)*
      (1+max (max |a.im| |b.im|) (max |s.im| |t.im|))^B

theorem regularized_eq_raw (q:ℕ) [NeZero q] (a b s t:ℂ)
    (ha:a.re=1/2) (hb:b.re=1/2) (hs:1/2<s.re) (ht:1/2<t.re) :
    rawRegularized q a b s t=raw q a b s t := by
  have hat : a+t≠1 := by intro he; have hh:=congrArg Complex.re he; simp only [Complex.add_re,Complex.one_re,ha] at hh; linarith
  have hbs : b+s≠1 := by intro he; have hh:=congrArg Complex.re he; simp only [Complex.add_re,Complex.one_re,hb] at hh; linarith
  have hbt : 1-b+t≠1 := by intro he; have hh:=congrArg Complex.re he; simp only [Complex.add_re,Complex.sub_re,Complex.one_re,hb] at hh; linarith
  have has : 1-a+s≠1 := by intro he; have hh:=congrArg Complex.re he; simp only [Complex.add_re,Complex.sub_re,Complex.one_re,ha] at hh; linarith
  unfold rawRegularized raw Zratio
  rw [B_eq q a b s t hat hbs,B_eq q (1-b) (1-a) s t hbt has]
  rw [show (1-b)+(1-a)=2-a-b by ring]
  ring

theorem off_pole_bound {ω η₀ B:ℝ} (hB:0≤B)
    (hin:∀ η:ℝ, 0<η → η<η₀ → ∀ ε:ℝ, 0<ε → ∃ C:ℝ, 0<C ∧
      ∀ (q:ℕ) [NeZero q], 1<q → ∀ a b s t:ℂ, box q η a b s t → ∃ V:ℂ,
        mainValue q a b s t V ∧ ‖GouParityRecovery.ratio q a b s t-V‖≤
        C*(q:ℝ)^(1-ω+ε)*(1+max (max |a.im| |b.im|) (max |s.im| |t.im|))^B)
    {η ε:ℝ} (hη:0<η) (hη₀:η<η₀) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 1<q → ∀ a b s t:ℂ,
      box q η a b s t → a+b≠1 →
      ‖GouParityRecovery.ratio q a b s t-rawRegularized q a b s t‖/(q:ℝ)≤
        C*(q:ℝ)^(-ω+ε)*(1+100*Real.log (2*(q:ℝ)))^B := by
  obtain ⟨C,hC,hb⟩ := hin η hη hη₀ ε hε
  refine ⟨C,hC,?_⟩
  intro q _ hq a b s t hbox hab
  obtain ⟨V,hV,hv⟩ := hb q hq a b s t hbox
  have he : V=raw q a b s t := by simpa only [mainValue,if_neg hab] using hV
  rw [he] at hv
  rw [regularized_eq_raw q a b s t hbox.1 hbox.2.1 (by linarith [hbox.2.2.1]) (by linarith [hbox.2.2.2.1])]
  have hq0 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  apply (div_le_iff₀ hq0).mpr
  apply hv.trans
  have hh : (1+max (max |a.im| |b.im|) (max |s.im| |t.im|))^B≤(1+100*Real.log (2*(q:ℝ)))^B := by
    apply Real.rpow_le_rpow (by positivity) (by linarith [hbox.2.2.2.2]) hB
  have hp : (q:ℝ)^(1-ω+ε)=(q:ℝ)^(-ω+ε)*(q:ℝ) := by
    calc
      _ = (q:ℝ)^((-ω+ε)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hq0,Real.rpow_one]
  rw [hp]
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤C*((q:ℝ)^(-ω+ε)*(q:ℝ)) by positivity)]

end
end GouRatiosInput
