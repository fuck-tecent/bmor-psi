import Conjectures.Goldbach.FctCube15.Obstructions
import Conjectures.Goldbach.FctCube15.Minus
import Conjectures.Goldbach.FctCube15.Orientations

namespace FctCube15

def QuadraticCases (s t v w : ℤ) : Prop :=
  IsCoprime s t ∧ ¬(3:ℤ) ∣ s ∧ IsCoprime v w ∧ ¬(3:ℤ) ∣ v ∧
  v % 2 = 1 ∧ w % 2 = 0 ∧ 1 < (v^2 - 3*w^2).natAbs ∧
  ((∃ m r : ℤ, w=10*m^2 ∧ H v w=5*r^2 ∧
    2*t^2=w*H v w ∧ (s^2+3*t^2=v*G v w ∨ s^2-3*t^2=v*G v w)) ∨
   (∃ m r : ℤ, v=m^2 ∧ G v w=r^2 ∧
    s^2=v*G v w ∧ t^2=v*G v w+2*(w*H v w)) ∨
   (s^2-3*t^2=7*(v*G v w)+12*(w*H v w) ∧ 2*t^2=4*(v*G v w)+7*(w*H v w)))

private theorem no_equal_twist {s v w : ℤ} (hc : IsCoprime v w)
    (h3 : ¬ (3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2)
    (he : 2*s^2=v*G v w) : False := by
  have hv := even_v_of_even_vG h3 hp ⟨_,he.symm⟩
  exact excludeG hc h3 hv (by omega) he

private theorem eliminate_zero {t v w : ℤ} (hc : IsCoprime v w)
    (h3 : ¬ (3:ℤ) ∣ v) (hp : v % 2 ≠ w % 2)
    (ho : t % 2=1) (he : t^2=w*H v w) : False := by
  have hv : v % 2 = 0 := by
    have h : t^2 % 2 = 1 := by rw [sq,Int.mul_emod,ho]; decide
    have hw : ¬ (2:ℤ) ∣ w := fun hd => by
      have h2 : (2:ℤ) ∣ t^2 := he.symm ▸ dvd_mul_of_dvd_left hd _
      omega
    omega
  exact excludeH hc h3 hv (by omega) he

set_option maxHeartbeats 900000 in
theorem reduceAB {s t σ h Y : ℤ} (ha : ABCandidate s t σ h Y) :
    ∃ v w : ℤ, QuadraticCases s t v w := by
  obtain ⟨hc,hs,hσ,hh,hy,he⟩ := ha
  obtain ⟨v,w,a,b,hc',hp,h3,rfl,hab,hr,hi⟩ := norm_fifth s t σ h Y hc hs hσ hh he
  refine ⟨v,w,hc,hs,hc',h3,?_⟩
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|hb
  · rcases hh with ⟨rfl,_⟩|⟨rfl,_,_,ht⟩
    · have he' : 2*t^2 = w*H v w := by linear_combination hi
      have hv := odd_v_of_even_wH h3 hp ⟨_,he'.symm⟩
      obtain ⟨m,r,hm,hg⟩ := residualH hc' h3 hp he'
      refine ⟨hv,by omega,hy,.inl ⟨m,r,hm,hg,he',?_⟩⟩
      rcases hσ with rfl|rfl
      · left; linear_combination hr
      · right; linear_combination hr
    · exact False.elim (eliminate_zero hc' h3 hp ht (by linarith only [hi]))
  · rcases hh with ⟨rfl,_⟩|⟨rfl,rfl,_,ht⟩
    · exfalso
      rcases hσ with rfl|rfl
      · apply no_equal_twist (s:=s) hc' h3 hp
        linear_combination 2*hr-3*hi
      · apply no_six hc h3 hp (σ:= -1) (.inr rfl)
        linear_combination 2*hr-3*hi
    · have hs' : s^2=v*G v w := by linarith only [hr,hi]
      have ht' : t^2=v*G v w+2*(w*H v w) := by linarith only [hi]
      have hv : v % 2 = 1 := by
        have hodd : t^2 % 2 = 1 := by rw [sq,Int.mul_emod,ht]; decide
        by_contra hne
        have hd : (2:ℤ) ∣ v*G v w := dvd_mul_of_dvd_left (by omega) _
        omega
      obtain ⟨m,r,hm,hg⟩ := residualG hc' h3 hp hs'
      exact ⟨hv,by omega,hy,.inr (.inl ⟨m,r,hm,hg,hs',ht'⟩)⟩
  · exfalso
    rcases hh with ⟨rfl,_⟩|⟨rfl,rfl,_,_⟩
    · rcases hσ with rfl|rfl
      · apply no_six hc h3 hp (σ:=1) (.inl rfl)
        linear_combination 2*hr+3*hi
      · apply no_equal_twist (s:=s) hc' h3 hp
        linear_combination 2*hr+3*hi
    · apply no_neg_one hc hc' hp h3
      · change s^2 = 7*(v*G v w)-12*(w*H v w)
        linarith only [hr,hi]
      · change t^2 = -(v*G v w)+2*(w*H v w)
        linarith only [hi]
  · obtain ⟨rfl,htw⟩ : a=7 ∧ (b=4 ∨ b= -4) := by tauto
    rcases hσ with rfl|rfl
    · exact False.elim (no_two hc hs hp htw hr hi)
    · obtain ⟨rfl,_⟩ := hh.resolve_right (by omega)
      rcases htw with rfl|rfl
      · have hv := odd_v_of_even_wH h3 hp (by omega)
        refine ⟨hv,by omega,hy,.inr (.inr ⟨?_,?_⟩)⟩
        · linear_combination hr
        · linear_combination hi
      · exact False.elim (no_minus_two hc h3 hp hr hi)

end FctCube15
