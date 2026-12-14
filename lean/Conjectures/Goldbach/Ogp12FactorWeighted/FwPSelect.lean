import Conjectures.Goldbach.Ogp12FactorWeighted.FwPSmall

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Finset PDisp
noncomputable section

def Badd (G : ℝ) (q : ℕ) : Prop := ∃ d : ℕ, G < (d:ℝ) ∧ d^2 ∣ q

theorem fwSquarePart {G : ℝ} {q : ℕ} (hq : 1 ≤ q) (hb : ¬ Badd G q) :
    ∃ m : ℕ, m ∣ q ∧ 1 ≤ m ∧ Squarefree m ∧ (q:ℝ) ≤ m*G^2 := by
  obtain ⟨m,d,hm,hd,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hq
  have h₁ : (d:ℝ) ≤ G := le_of_not_gt fun h => hb ⟨d,h,⟨m,he.symm⟩⟩
  refine ⟨m,⟨d^2,by rw [mul_comm m,he]⟩,hm,hs,?_⟩
  rw [← he,Nat.cast_mul,Nat.cast_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2) (Nat.cast_nonneg _)

lemma fw_coprime_choice {q r s d m : ℕ} (hs : 0 < s) (he : r*s=q) (hd : d^2*m=q)
    (hm : Squarefree m) (hdiv : s ∣ m) (hcop : s.Coprime d) : r.Coprime s := by
  obtain ⟨u,hu⟩ := hdiv
  have hsu := Nat.coprime_of_squarefree_mul (hu ▸ hm : Squarefree (s*u))
  have h : r = d^2*u := by
    apply Nat.eq_of_mul_eq_mul_right hs
    rw [he, ← hd,hu]; ring
  rw [h]
  exact Nat.coprime_mul_iff_left.mpr ⟨hcop.symm.pow_left 2,hsu.symm⟩

theorem fwSelect {G P : ℝ} {q r₀ s₀ : ℕ} (hG : 2 ≤ G) (hP : 2 ≤ P)
    (hq : 1 ≤ q) (ht : PDisp.T q ≤ G^4) (hb : ¬ Badd G q) (he : r₀*s₀=q) :
    ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ r*s=q ∧ r₀ ∣ r ∧ s ∣ s₀ ∧ r.Coprime s ∧
        Squarefree s ∧ (∀ p : ℕ, p.Prime → p ∣ s → P < (p:ℝ)) ∧
        (r:ℝ) ≤ r₀*G^3*P^(4*Real.log G / Real.log 2) := by
  obtain ⟨m,d,hm,hd,he',hs⟩ := Nat.sq_mul_squarefree_of_pos hq
  have h₁ : (d:ℝ) ≤ G := le_of_not_gt fun h => hb ⟨d,h,⟨m,he'.symm⟩⟩
  have hdiv : s₀ ∣ d^2*m := by rw [he',← he]; exact dvd_mul_left _ _
  obtain ⟨b,v,hb',hv,hev⟩ := Nat.dvd_mul.mp hdiv
  have hsv := hs.squarefree_of_dvd hv
  let e := v.gcd d
  let w := v/e
  have hew : e*w = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv' : w ∣ v := ⟨e, by rw [mul_comm,hew]⟩
  have hw : w.Coprime d := Nat.coprime_div_gcd_of_squarefree hsv
  have hsw := hsv.squarefree_of_dvd hv'
  obtain ⟨u,s,k,hus,hu,hk,hrough⟩ := fw_extract_small hsw P hP
  have hmw : w ∣ m := hv'.trans hv
  have hmq : m ∣ q := ⟨d^2, by rw [mul_comm,he']⟩
  have hcnt := fw_count_small hP hG (hk.trans (fw_T_mono hq (hmw.trans hmq))) ht
  have hds : s ∣ w := ⟨u,by rw [mul_comm,hus]⟩
  have hss := hsw.squarefree_of_dvd hds
  have hsp : 0 < s := Nat.pos_of_ne_zero hss.ne_zero
  let r := r₀ * (b*e) * u
  have hs0 : b*e*u*s = s₀ := by rw [mul_assoc,hus,mul_assoc,hew,hev]
  have hrs : r*s=q := by dsimp [r]; rw [mul_assoc,mul_assoc, ← mul_assoc (b*e),hs0,he]
  have hrp : 0 < r := Nat.pos_of_dvd_of_pos (show r ∣ q from ⟨s,hrs.symm⟩) hq
  refine ⟨r,s,hrp,hsp,hrs,⟨b*e*u, mul_assoc _ _ _⟩,⟨b*e*u,by rw [mul_comm,hs0]⟩,
    fw_coprime_choice hsp hrs he' hs (hds.trans hmw) (hw.of_dvd_left hds),hss,hrough,?_⟩
  have heG : (e:ℝ) ≤ G :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.gcd_dvd_right v d))).trans h₁
  have hbG : (b:ℝ) ≤ G^2 := by
    have : b ≤ d^2 := Nat.le_of_dvd (by positivity) hb'
    exact (Nat.cast_le.mpr this).trans (by rw [Nat.cast_pow]; gcongr)
  dsimp [r]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  have h₂ := hu.trans hcnt
  calc
    _ ≤ (r₀:ℝ) * (G^2 * G) * P^(4*Real.log G / Real.log 2) := by gcongr
    _ = _ := by ring

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
