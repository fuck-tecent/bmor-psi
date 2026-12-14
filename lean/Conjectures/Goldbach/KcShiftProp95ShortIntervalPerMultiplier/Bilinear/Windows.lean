import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Born
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Windows
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical
noncomputable section

def reflectCells (H : ℕ) (N : ℤ) (T : ℕ → ℝ × ℝ) (a : ℕ) : ℝ × ℝ :=
  ((H:ℝ)+(N:ℝ)-(T a).2,(H:ℝ)+(N:ℝ)-(T a).1)

lemma reflect_lo (H : ℕ) (N : ℤ) (T : ℕ → ℝ × ℝ) (a : ℕ) :
    ((H:ℝ)-(reflectCells H N T a).2)/(a:ℝ) = ((T a).1-(N:ℝ))/(a:ℝ) := by
  unfold reflectCells
  congr 1
  ring

lemma reflect_hi (H : ℕ) (N : ℤ) (T : ℕ → ℝ × ℝ) (a : ℕ) :
    ((H:ℝ)-(reflectCells H N T a).1)/(a:ℝ) = ((T a).2-(N:ℝ))/(a:ℝ) := by
  unfold reflectCells
  congr 1
  ring

lemma reflect_meet (H : ℕ) (N : ℤ) (T : ℕ → ℝ × ℝ) (a b : ℕ) :
    KcThm114.WindowsMeet H (reflectCells H N T) a b ↔
      Wide.Born.WindowsMeet (N:ℝ) T a b := by
  unfold KcThm114.WindowsMeet Wide.Born.WindowsMeet
  rw [reflect_lo,reflect_lo,reflect_hi,reflect_hi]
  have he (i : ℕ) (r : ℝ) : ((N:ℝ)-r)/(i:ℝ) = -((r-(N:ℝ))/(i:ℝ)) := by
    rw [← neg_div]
    congr 1
    ring
  simp only [he,max_le_iff,le_min_iff,neg_le_neg_iff]
  tauto

lemma reflect_nu (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (T : ℕ → ℝ × ℝ) (Y a : ℕ) :
    KcThm114.nuY H k lam (reflectCells H N T) Y a = Wide.Born.nuY H (N:ℝ) k lam T Y a := by
  unfold KcThm114.nuY Wide.Born.nuY Wide.Born.Nb
  have hf : (KcThm26.AY H k lam Y).filter (fun b => KcThm114.WindowsMeet H (reflectCells H N T) a b) =
      (KcThm26.AY H k lam Y).filter (fun b => Wide.Born.WindowsMeet (N:ℝ) T a b) :=
    filter_congr (fun b _ => reflect_meet H N T a b)
  rw [hf]

theorem window_cover_fixed (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (hadm : KcSec10.Bil.Adm k lam)
    (hV : ∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet H k lam i, (1:ℝ)/ℓ)
    (x l : ℝ) (hl : 0 < l) (hlx : l ≤ x) (hN : |(N:ℝ)| ≤ x)
    (T : ℕ → ℝ × ℝ) (Y : ℕ) (hY : 1 ≤ Y)
    (hT : ∀ a ∈ KcThm26.AY H k lam Y, (N:ℝ) ≤ (T a).1 ∧ (T a).2 ≤ x ∧ (T a).2-(T a).1 = l)
    (U : Finset ℕ) (hU : U ⊆ KcThm26.AY H k lam Y) :
    ∃ zs : Finset ℝ,
      (∀ a ∈ U, ∃ z ∈ zs, z ≤ ((T a).1-(N:ℝ))/a ∧ ((T a).2-(N:ℝ))/a ≤ z+3*l/Y) ∧
      (zs.card:ℝ) ≤ 9*x/l ∧
      (∀ ν : ℝ, 0 < ν → (∀ a ∈ U, ν < Wide.Born.nuY H (N:ℝ) k lam T Y a) → (zs.card:ℝ)*ν ≤ 6) := by
  have hNhi := (abs_le.mp hN).2
  have hNlo := (abs_le.mp hN).1
  let Pm := (H:ℝ)+(N:ℝ)-x
  have hPm : Pm ≤ H := by unfold Pm; linarith
  have hTr : ∀ a ∈ KcThm26.AY H k lam Y, Pm ≤ (reflectCells H N T a).1 ∧
      (reflectCells H N T a).2 ≤ H ∧ (reflectCells H N T a).2-(reflectCells H N T a).1 = l := by
    intro a ha
    obtain ⟨h1,h2,h3⟩ := hT a ha
    unfold Pm reflectCells
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨zs,hz,hzc,hd⟩ := KcSec10.Bil.window_cover H k lam hadm hV Pm l hl hPm (reflectCells H N T) Y hTr hY U hU
  refine ⟨zs, ?_, ?_, ?_⟩
  · intro a ha
    simpa only [reflect_lo,reflect_hi] using hz a ha
  · refine hzc.trans ?_
    apply (le_div_iff₀ hl).mpr
    rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul]
    dsimp only [Pm]
    linarith
  · intro ν hν hv
    exact hd ν hν (fun a ha => (hv a ha).trans_eq (reflect_nu H N k lam T Y a).symm)
end
end KcShift95.Bilinear
