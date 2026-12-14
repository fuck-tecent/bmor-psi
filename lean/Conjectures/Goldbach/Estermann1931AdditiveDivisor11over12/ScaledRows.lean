import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.RowLayers
open Finset
namespace Estermann

theorem mem_scaled_rows {g L H u : ℕ} (hg : 0 < g) :
    g*u ∈ Ioc L H ↔ u ∈ Ioc (L/g) (H/g) := by
  simp only [mem_Ioc, Nat.div_lt_iff_lt_mul hg, Nat.le_div_iff_mul_le hg, Nat.mul_comm g u]

theorem scaled_width {g Q L H : ℕ} (hg : 0 < g) (h : H ≤ L+g*Q) :
    (Ioc (L/g) (H/g)).card ≤ Q := by
  have hw : H/g ≤ (L+g*Q)/g := Nat.div_le_div_right h
  rw [Nat.add_mul_div_left L Q hg] at hw
  rw [Nat.card_Ioc]
  omega

theorem sum_gcd_layer {g Q L H : ℕ} (hg : 0 < g) (F : ℕ → ℝ) :
    ∑ x ∈ (Ioc L H).filter (fun x => x.gcd (g*Q)=g), F x =
    ∑ u ∈ (Ioc (L/g) (H/g)).filter (fun u => u.Coprime Q), F (g*u) := by
  symm
  apply sum_bij (fun u _ => g*u)
  · intro u hu
    obtain ⟨hi,hc⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_scaled_rows hg).2 hi, by rw [Nat.gcd_mul_left,hc.gcd_eq_one,Nat.mul_one]⟩
  · intro u _ v _ he
    exact Nat.eq_of_mul_eq_mul_left hg he
  · intro x hx
    obtain ⟨hi,he⟩ := mem_filter.mp hx
    have hd : g ∣ x := he ▸ Nat.gcd_dvd_left x (g*Q)
    obtain ⟨u,rfl⟩ := hd
    rw [Nat.gcd_mul_left] at he
    refine ⟨u, mem_filter.mpr ⟨(mem_scaled_rows hg).1 hi, ?_⟩,rfl⟩
    exact Nat.eq_of_mul_eq_mul_left hg (he.trans (Nat.mul_one g).symm)
  · intros; rfl
end Estermann
