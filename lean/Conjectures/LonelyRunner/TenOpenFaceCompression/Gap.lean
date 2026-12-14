import Conjectures.LonelyRunner.TenOpenFaceCompression.GapMass
import Conjectures.LonelyRunner.TenOpenFaceCompression.BadSmall
namespace TFace
open Finset
open scoped Classical

theorem gap (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10))
    (hh : 0<h) (hc : S.card = 10) (hd : ∀ i∈S, cap S.card < d h a i) (i j : Fin 10)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hov : (h:ℤ) ≤ 1210 * ∑ k ∈ range h, bad 1 (x h a φ i k) * bad 1 (x h a φ j k)) :
    ∃ out, Spec h a φ S out 1 ∧ Gap h a φ S out := by
  let D := d h a i
  let E := h/D
  have hp : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hd i hi)
  have hg : 0 < Nat.gcd h (a i) := Nat.gcd_pos_of_pos_left _ hh
  have hhg : D * Nat.gcd h (a i) = h := Nat.div_mul_cancel (Nat.gcd_dvd_left h (a i))
  have eg : E = Nat.gcd h (a i) := by
    change h/D = _
    exact (congrArg (fun n => n / D) hhg.symm).trans (Nat.mul_div_cancel_left _ hp)
  have ep : 0 < E := eg.symm ▸ hg
  have eq : D * E = h := by rw [eg, hhg]
  have dv : E ∣ a i := eg.symm ▸ Nat.gcd_dvd_right h (a i)
  have cop : Nat.Coprime (a i / E) D := by
    rw [eg]
    exact (Nat.coprime_div_gcd_div_gcd hg).symm
  obtain ⟨w,hw,wi⟩ := Nat.exists_mul_mod_eq_of_coprime 1 cop hp.ne'
  rw [Nat.mul_comm] at wi
  let r := fun z => ∑ t ∈ range E, saved h a φ S i (w*z+D*t)
  have pos : 0 < ∑ z ∈ range D, r z := by
    unfold r
    rw [sumGrid hp ep eq wi _ (saved_mod h a φ S hh i)]
    exact savePos h a φ S hh hc hd i j hi hj hne hov
  obtain ⟨z,_,hz,pz⟩ := findSeek D r hp pos
  have g : good h a φ i (w*z) := by
    unfold r at pz
    rw [rowMass h a φ S hp ep eq i hi dv] at pz
    split at pz <;> first | assumption | omega
  have per (t : ℕ) := (goodPeriod hp ep eq a φ i dv (w*z) t).mpr g
  unfold r at pz
  simp only [saved, ite_eq_left (per _)] at pz
  obtain ⟨l,_,hl,pl⟩ := findSeek E (fun t => score h a φ S (w*z+D*t)) ep pz
  have ok' : ok h a φ S ((w*z+D*l) % h) :=
    fun n hn => (good_mod h a φ n _ hh).mpr (score_ok pl n hn)
  refine ⟨some ((w*z+D*l) % h), ⟨?_,?_,?_⟩, i,hi,w,hw,wi,z,l,?_,hl,rfl⟩
  · exact iff_of_false (by simp) (not_not.mpr ⟨_,Nat.mod_lt _ hh,ok'⟩)
  · rintro k he
    cases he
    exact ⟨Nat.mod_lt _ hh,ok'⟩
  · rw [hc]; decide
  · unfold r at hz
    simp_rw [rowMass h a φ S hp ep eq i hi dv] at hz
    exact hz

end TFace
