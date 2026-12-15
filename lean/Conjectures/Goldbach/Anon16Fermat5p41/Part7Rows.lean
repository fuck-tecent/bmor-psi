import Conjectures.Goldbach.Anon16Fermat5p41.Part8Core



section
namespace Fermat541.C41
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

theorem Gap.mul_of_lt (g : Gap b r z) (h : Gap b s w) (hb : Prime b)
    (hw : ¬ b ∣ w) (hr : r < s) : Gap b r (z*w) := by
  obtain ⟨x,u,hu,_⟩ := h
  have hx : ¬ b ∣ x := by
    intro hd
    apply hw
    rw [hu,sq]
    exact dvd_add (dvd_mul_of_dvd_left hd _)
      (dvd_mul_of_dvd_left (dvd_pow_self b (Nat.succ_ne_zero _)) _)
  apply (g.mul_square hb hx).shift
  rw [hu,mul_add,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _) _

end Fermat541.C41

namespace Fermat541.C41
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]

structure Supported (z : K) : Prop where
  nz : z ≠ 0
  evenVal : ∀ w : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ w.asIdeal → IsSquare (w.valuation K z)
  norm : IsSquare (Algebra.norm ℚ z) ∨ IsSquare (-Algebra.norm ℚ z)

theorem Supported.mul {z w : K} (hz : Supported z) (hw : Supported w) : Supported (z*w) := by
  refine ⟨mul_ne_zero hz.nz hw.nz,fun v h => ?_,?_⟩
  · rw [map_mul]
    exact (hz.evenVal v h).mul (hw.evenVal v h)
  rw [map_mul]
  rcases hz.norm with h|h <;> rcases hw.norm with k|k
  · exact Or.inl (h.mul k)
  · exact Or.inr (by simpa only [mul_neg] using h.mul k)
  · exact Or.inr (by simpa only [neg_mul] using h.mul k)
  · exact Or.inl (by simpa only [neg_mul_neg] using h.mul k)

theorem of_divisor {c : 𝓞 K} (hd : c ∣ 5) (hn : IsSquare (Algebra.norm ℤ c)) :
    Supported (c:K) := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at hd
  refine ⟨by simpa using hc,fun w h => ?_, Or.inl ?_⟩
  · have hm : c ∉ w.asIdeal := fun hh => h (Ideal.mem_of_dvd w.asIdeal hd hh)
    rw [RingOfIntegers.coe_eq_algebraMap,w.valuation_eq_one_iff_notMem.mpr hm]
    exact IsSquare.one
  rw [← Algebra.coe_norm_int]
  exact hn.map (Int.castRingHom ℚ)

def BasisRow (b : 𝓞 K) (r : ℕ) : Prop :=
  ∃ c : 𝓞 K, Supported (c:K) ∧ ¬ b ∣ c ∧ Gap b r c

def Fits (r : ℕ) := r < 40 ∧ r ≠ 22 ∧ r ≠ 24

def Rows (b : 𝓞 K) (s m : ℕ) (I : Type) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ m ∧ ∃ f : I → 𝓞 K, (∃ i, f i = 1) ∧
    (∀ i, Supported (f i:K) ∧ ¬ b ∣ f i) ∧
    ∀ i j, i ≠ j → ∃ n, s ≤ n ∧ Fits n ∧ Gap b n (f i*f j)

theorem rows_step {b : 𝓞 K} {I : Type} [Fintype I] {r : ℕ}
    {s m : ℕ} (hp : Prime b) (hr : Fits r) (hlt : r < s) (h : BasisRow b r) (hf : Rows b s m I) :
    Rows b r (m+1) (Bool × I) := by
  obtain ⟨u,hsu,hu,hg⟩ := h
  obtain ⟨hc,g,⟨i0,h0⟩,hn,hs⟩ := hf
  have hh (i j : I) : Gap b r (u*(g i*g j)) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hg.mul_square hp (hn j).2
    obtain ⟨n,hl,_,hij⟩ := hs i j he
    exact hg.mul_of_lt hij hp (fun h => (hp.dvd_or_dvd h).elim (hn i).2 (hn j).2) (by omega)
  refine ⟨?_,fun p => if p.1 then u*g p.2 else g p.2,⟨(false,i0),h0⟩,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,pow_succ']
  · rintro ⟨a,i⟩
    cases a
    · exact hn i
    · change Supported ((u*g i : 𝓞 K):K) ∧ ¬ b ∣ u*g i
      rw [RingOfIntegers.coe_eq_algebraMap,map_mul]
      exact ⟨hsu.mul (hn i).1, fun h => (hp.dvd_or_dvd h).elim hu (hn i).2⟩
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hl,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',hij⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b r (g i*(u*g j))
    rw [mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b r (u*g i*g j)
    rw [mul_assoc]
    exact hh i j
  · obtain ⟨n,hl,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap b n (u*g i*(u*g j))
    rw [show u*g i*(u*g j) = g i*g j*u^2 by ring]
    exact hij.mul_square hp hu

def Pivot (r : ℕ) : Prop := r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 20 ∨ r = 21 ∨ r = 25 ∨ r = 31 ∨ r = 34
instance (r : ℕ) : Decidable (Pivot r) := by unfold Pivot; infer_instance
instance (r : ℕ) : Decidable (Fits r) := by unfold Fits; infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem rows_full {b : 𝓞 K} (hp : Prime b) (h : ∀ r, Pivot r → BasisRow b r) :
    ∃ (I : Type) (_ : Fintype I), Rows b 0 23 I := by
  refine ⟨Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Unit,inferInstance,?_⟩
  apply rows_step (s:=1) hp (by decide) (by decide) (h 0 (by decide))
  apply rows_step (s:=2) hp (by decide) (by decide) (h 1 (by decide))
  apply rows_step (s:=3) hp (by decide) (by decide) (h 2 (by decide))
  apply rows_step (s:=4) hp (by decide) (by decide) (h 3 (by decide))
  apply rows_step (s:=5) hp (by decide) (by decide) (h 4 (by decide))
  apply rows_step (s:=6) hp (by decide) (by decide) (h 5 (by decide))
  apply rows_step (s:=7) hp (by decide) (by decide) (h 6 (by decide))
  apply rows_step (s:=8) hp (by decide) (by decide) (h 7 (by decide))
  apply rows_step (s:=9) hp (by decide) (by decide) (h 8 (by decide))
  apply rows_step (s:=10) hp (by decide) (by decide) (h 9 (by decide))
  apply rows_step (s:=11) hp (by decide) (by decide) (h 10 (by decide))
  apply rows_step (s:=12) hp (by decide) (by decide) (h 11 (by decide))
  apply rows_step (s:=13) hp (by decide) (by decide) (h 12 (by decide))
  apply rows_step (s:=14) hp (by decide) (by decide) (h 13 (by decide))
  apply rows_step (s:=16) hp (by decide) (by decide) (h 14 (by decide))
  apply rows_step (s:=17) hp (by decide) (by decide) (h 16 (by decide))
  apply rows_step (s:=18) hp (by decide) (by decide) (h 17 (by decide))
  apply rows_step (s:=20) hp (by decide) (by decide) (h 18 (by decide))
  apply rows_step (s:=21) hp (by decide) (by decide) (h 20 (by decide))
  apply rows_step (s:=25) hp (by decide) (by decide) (h 21 (by decide))
  apply rows_step (s:=31) hp (by decide) (by decide) (h 25 (by decide))
  apply rows_step (s:=34) hp (by decide) (by decide) (h 31 (by decide))
  apply rows_step (s:=35) hp (by decide) (by decide) (h 34 (by decide))
  refine ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i => ?_,fun i j h => False.elim (h (Subsingleton.elim i j))⟩
  rw [RingOfIntegers.coe_eq_algebraMap,map_one]
  exact ⟨⟨one_ne_zero,fun w _ => by rw [map_one];exact IsSquare.one,
    Or.inl (by rw [map_one];exact IsSquare.one)⟩,mt isUnit_of_dvd_one hp.not_isUnit⟩

end Fermat541.C41
end
