import Conjectures.Goldbach.Anon16Fermat5p47.Part8Core
import Conjectures.Goldbach.Anon16Fermat5p47.Part1Parity

/- The scaled unit and gap arguments follow Anon16Fermat5p29, Parts 7 and 8. -/
noncomputable section
namespace Fermat547.D47
open NumberField
theorem scale_term (i j : ℕ) (h : 26*47 ≤ j*47 + 26*i) :
    (5:𝓞 K)^26 ∣ 5^j*lambda^i := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd,
    ← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 47 ≠ 0),
    Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm i,pow_mul lambda,lambda_pow,mul_pow,
    ←pow_mul,mul_left_comm,←pow_add]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _



def BasisGap (r : ℕ) : Prop :=
  ∃ u : (𝓞 K)ˣ, ∀ {D : Type} [CommRing D] (φ : 𝓞 K →+* D),
    Prime (φ lambda) → IsUnit (5:D) → Gap (φ lambda) r (φ u.val)

theorem scaled_row {r : ℕ} (d a c x t k : 𝓞 K)
    (ha : (5:𝓞 K)^26 ∣ a) (hc : (5:𝓞 K)^26 ∣ c)
    (hinv : a*c=5^52)
    (hg : 5^78*d*a=x^2+lambda^(2*r+1)*(1+2*k+lambda*t)) :
    ∃ u : (𝓞 K)ˣ, ∀ {D : Type} [CommRing D] (φ : 𝓞 K →+* D),
      Prime (φ lambda) → IsUnit (5:D) → Gap (φ lambda) r (φ d * φ u.val) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨w,hw⟩ := hc
  have hi : u*w=1 := by
    apply mul_left_cancel₀ (by norm_num : (5:𝓞 K)^52 ≠ 0)
    rw [hu,hw] at hinv
    linear_combination hinv
  refine ⟨⟨u,w,hi,by rw [mul_comm,hi]⟩,?_⟩
  intro D inst φ hp h5
  change Gap (φ lambda) r (φ d * φ u)
  have hd : φ lambda ∣ (2:D) := by
    apply (h5.pow 26).dvd_mul_right.mp
    rw [←show φ lambda ^ 47 = 2 * 5^26 by rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]]
    exact dvd_pow_self _ (by decide)
  have hh : Gap (φ lambda) r (φ d * φ u * ((5:D)^52)^2) := by
    refine ⟨φ x,1+2*φ k+φ lambda*φ t,?_,?_⟩
    · have he := congrArg φ hg
      rw [hu] at he
      simp only [map_mul,map_pow,map_add,map_one,map_ofNat] at he
      linear_combination he
    · intro h
      apply hp.not_isUnit
      apply isUnit_of_dvd_one
      have h' := dvd_sub h (dvd_mul_right (φ lambda) (φ t))
      rw [add_sub_cancel_right] at h'
      simpa only [add_sub_cancel_right] using dvd_sub h' (dvd_mul_of_dvd_left hd (φ k))
  obtain ⟨v,hv⟩ := (h5.pow 52).exists_right_inv
  have hn : ¬φ lambda ∣ v := fun h =>
    hp.not_isUnit (isUnit_of_dvd_one (hv ▸ dvd_mul_of_dvd_right h ((5:D)^52)))
  have H := hh.mul_square hp hn
  rwa [mul_assoc,←mul_pow,hv,one_pow,mul_one] at H


theorem from_row {r : ℕ} (a c x t k : 𝓞 K)
    (ha : (5:𝓞 K)^26 ∣ a) (hc : (5:𝓞 K)^26 ∣ c)
    (hinv : a*c=5^52)
    (hg : 5^78*a=x^2+lambda^(2*r+1)*(1+2*k+lambda*t)) : BasisGap r := by
  obtain ⟨u,hu⟩ := scaled_row (r:=r) 1 a c x t k ha hc hinv (by rw [mul_one]; exact hg)
  refine ⟨u,fun φ hp h5 => ?_⟩
  simpa only [map_one,one_mul] using hu φ hp h5

section
variable {D : Type} [CommRing D] {φ : 𝓞 K →+* D}
variable {I : Type*} [Fintype I] {r : ℕ}

def Family (a₃ a₁ : ℕ) (φ : 𝓞 K →+* D) (r m : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ m ∧ ∃ f : I → (𝓞 K)ˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ (n < 46 ∧ n ≠ a₃ ∧ n ≠ a₁) ∧
      Gap (φ lambda) n (φ (f i).val * φ (f j).val)

variable {a₃ a₁ : ℕ}

theorem family_empty (φ : 𝓞 K →+* D) : Family a₃ a₁ φ 46 0 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add {s m : ℕ} (hp : Prime (φ lambda)) (h5 : IsUnit (5:D))
    (hr : r < 46 ∧ r ≠ a₃ ∧ r ≠ a₁) (hlt : r < s) (h : BasisGap r)
    (hf : Family a₃ a₁ φ s m I) : Family a₃ a₁ φ r (m+1) (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  have hg := hu φ hp h5
  obtain ⟨hc,g,⟨i0,h0⟩,hs⟩ := hf
  have hnd (a : (𝓞 K)ˣ) : ¬φ lambda ∣ φ a.val :=
    fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd (a.isUnit.map φ))
  have hh (i j : I) : Gap (φ lambda) r (φ u.val*(φ (g i).val*φ (g j).val)) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hg.mul_square hp (hnd (g j))
    obtain ⟨n,hn,_,hij⟩ := hs i j he
    have hab := hnd (g i*g j)
    rw [Units.val_mul,map_mul] at hab
    exact Fermat547.C47.Gap.mul_of_lt (r:=r) (s:=n) hg hij hp hab (by omega)
  refine ⟨?_,fun p => if p.1 then u * g p.2 else g p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,pow_succ']
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',hij⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap _ r (φ (g i).val*φ (u*(g j)).val)
    rw [Units.val_mul,map_mul,mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap _ r (φ (u*(g i)).val*φ (g j).val)
    rw [Units.val_mul,map_mul,mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap _ n (φ (u*g i).val*φ (u*g j).val)
    simp only [Units.val_mul,map_mul]
    rw [show φ u.val * φ (g i).val * (φ u.val * φ (g j).val) =
      φ (g i).val * φ (g j).val * (φ u.val)^2 by ring]
    exact hij.mul_square hp (hnd u)


def Words : ℕ → Type
  | 0 => Unit
  | m+1 => Bool × Words m

instance wordsFinite : (m : ℕ) → Fintype (Words m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m+1 => @instFintypeProd Bool (Words m) _ (wordsFinite m)

abbrev Code := Words 24

def Rows (a₃ a₁ : ℕ) : ℕ → ℕ → Prop
  | _, 0 => True
  | s, m+1 => ∃ i, s ≤ i ∧ (i < 46 ∧ i ≠ a₃ ∧ i ≠ a₁) ∧
      BasisGap i ∧ Rows a₃ a₁ (i+1) m

theorem assemble (hp : Prime (φ lambda)) (h5 : IsUnit (5:D)) {s m : ℕ} (h : Rows a₃ a₁ s m) :
    Family a₃ a₁ φ s m (Words m) := by
  induction m generalizing s with
  | zero =>
    exact ⟨by decide,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim (α := Unit) i j))⟩
  | succ m ih =>
    rw [Rows] at h
    obtain ⟨i,hsi,hi,hg,hrest⟩ := h
    obtain ⟨hc,f,hf,hd⟩ := family_add hp h5 hi (Nat.lt_succ_self i) hg (ih hrest)
    refine ⟨hc,f,hf,?_⟩
    intro x y hxy
    obtain ⟨r,hr,hr',hgap⟩ := hd x y hxy
    exact ⟨r,hsi.trans hr,hr',hgap⟩

end

/-- A unit can move the leading odd term of a residue disc to a missing index. -/
def Twist (t r : ℕ) : Prop :=
  ∃ u : (𝓞 K)ˣ, ∀ {D : Type} [CommRing D] (φ : 𝓞 K →+* D),
    Prime (φ lambda) → IsUnit (5:D) →
    Gap (φ lambda) r (φ (125+lambda^2*(t : 𝓞 K)) * φ u.val)

def LocalData : Prop :=
  ∃ a₃ a₁ : ℕ, a₃ < 47 ∧ a₁ < 47 ∧ Rows a₃ a₁ 0 24 ∧
    (a₃ = 24 ∨ Twist 3 a₃) ∧ (a₁ = 35 ∨ Twist 1 a₁)

end Fermat547.D47
end
