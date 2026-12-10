import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared2
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared4
import Mathlib

section

namespace B33TagFrequency

open B33OffShortShift B33CrossCount B33WindowTranslate B33SharedPeriod
open AddChar ZMod
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section

private theorem pair_residue {d f : ℕ} {a b : ℤ}
    (h : ((d.gcd f:ℕ):ℤ) ∣ b-a) :
    ∃ r : ℤ, (d:ℤ) ∣ r-a ∧ (f:ℤ) ∣ r-b := by
  obtain ⟨t, ht⟩ := h
  have hbez := Nat.gcd_eq_gcd_ab d f
  refine ⟨a+(d:ℤ)*Nat.gcdA d f*t, ⟨Nat.gcdA d f*t, by ring⟩,
    ⟨-Nat.gcdB d f*t, ?_⟩⟩
  linear_combination -ht - t*hbez

theorem tag_bases {d e f g : ℕ} {k : ℤ}
    (hdf : ((d.gcd f:ℕ):ℤ) ∣ k) (heg : ((e.gcd g:ℕ):ℤ) ∣ k) :
    ∃ α β : ℤ, (d:ℤ) ∣ α ∧ (f:ℤ) ∣ α+k ∧ (e:ℤ) ∣ β ∧ (g:ℤ) ∣ β-k := by
  obtain ⟨α, hd, hf⟩ := pair_residue (a := 0) (b := -k)
    (by simpa only [sub_zero] using dvd_neg.mpr hdf)
  obtain ⟨β, he, hg⟩ := pair_residue (a := 0) (b := k)
    (by simpa only [sub_zero] using heg)
  exact ⟨α, β, by simpa only [sub_zero] using hd, by simpa only [sub_neg_eq_add] using hf,
    by simpa only [sub_zero] using he, hg⟩

private theorem pair_congruence {d f : ℕ} {x s t : ℤ}
    (hd : (d:ℤ) ∣ s) (hf : (f:ℤ) ∣ s+t) :
    ((d:ℤ) ∣ x ∧ (f:ℤ) ∣ x+t) ↔ ((d.lcm f:ℕ):ℤ) ∣ x-s := by
  rw [show (((d.lcm f:ℕ):ℤ) ∣ x-s) ↔ (d:ℤ) ∣ x-s ∧ (f:ℤ) ∣ x-s by
    simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Nat.lcm_dvd_iff]]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨dvd_sub h₁ hd, by simpa only [add_sub_add_right_eq_sub] using dvd_sub h₂ hf⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by simpa only [sub_add_cancel] using dvd_add h₁ hd,
      by rw [show x+t=(x-s)+(s+t) by ring]; exact dvd_add h₂ hf⟩

theorem tags_iff (p q d e f g : ℕ) (x : Point) (k α β : ℤ)
    (hd : (d:ℤ) ∣ α) (hf : (f:ℤ) ∣ α+k)
    (he : (e:ℤ) ∣ β) (hg : (g:ℤ) ∣ β-k) :
    tagged p q d e f g x k ↔
      ((d.lcm f:ℕ):ℤ) ∣ x.1-q*α ∧ ((e.lcm g:ℕ):ℤ) ∣ x.2-p*β := by
  have h₁ := pair_congruence (x := x.1) (t := (q:ℤ)*k)
    (dvd_mul_of_dvd_right hd (q:ℤ))
    (by simpa only [mul_add] using dvd_mul_of_dvd_right hf (q:ℤ))
  have hg' : (g:ℤ) ∣ (p:ℤ)*β+ -((p:ℤ)*k) := by
    rw [show (p:ℤ)*β+ -((p:ℤ)*k)=(p:ℤ)*(β-k) by ring]
    exact dvd_mul_of_dvd_right hg (p:ℤ)
  have h₂ := pair_congruence (x := x.2) (t := -((p:ℤ)*k))
    (dvd_mul_of_dvd_right he (p:ℤ)) hg'
  rw [← h₁, ← h₂]
  simp only [tagged, ← sub_eq_add_neg]
  tauto

private theorem line_second {N p q B α a : ℤ} :
    (∃ b : ℤ, p*a+q*b=N ∧ B ∣ b-p*α) ↔ q*B ∣ p*a+p*q*α-N := by
  constructor
  · rintro ⟨b,hb,⟨t,ht⟩⟩
    exact ⟨-t, by linear_combination hb - q*ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨p*α-B*t, by linear_combination ht, ⟨-t, by ring⟩⟩

private theorem gate_inverse {N p q c D α β P K : ℤ} (hD : D ∣ c)
    (hp : p*P+c*K=1) :
    D ∣ N-p*q*(α+β) ↔ D ∣ N*P-q*(α+β) := by
  obtain ⟨v,hv⟩ := hD
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨P*t-v*K*q*(α+β), ?_⟩
    linear_combination P*ht + q*(α+β)*hp - K*q*(α+β)*hv
  · rintro ⟨t,ht⟩
    refine ⟨p*t+v*K*N, ?_⟩
    linear_combination p*ht - N*hp + K*N*hv

theorem row_gate {N p q A B D α β a : ℤ}
    (hDA : D ∣ A) (hDB : D ∣ q*B)
    (ha : A ∣ a-q*α) (hb : ∃ b : ℤ, p*a+q*b=N ∧ B ∣ b-p*β) :
    D ∣ N-p*q*(α+β) := by
  have h₁ := dvd_mul_of_dvd_right (hDA.trans ha) p
  have h₂ := hDB.trans (line_second.mp hb)
  have h := dvd_sub h₁ h₂
  convert h using 1
  ring

theorem row_residue {N p q A B D A₀ C α β P K V L a R : ℤ}
    (hA : A=D*A₀) (hc : q*B=D*C) (hnD : D ≠ 0)
    (hp : p*P+(q*B)*K=1) (hV : A₀*V+C*L=1)
    (hR : N*P-q*(α+β)=D*R) :
    (A ∣ a-q*α ∧ ∃ b : ℤ, p*a+q*b=N ∧ B ∣ b-p*β) ↔
      A*C ∣ a-(q*α+A*V*R) := by
  have transform (z : ℤ) :
      q*B ∣ p*(q*α+A*z)+p*q*β-N ↔ C ∣ z-V*R := by
    rw [show p*(q*α+A*z)+p*q*β-N=p*A*z+q*p*(α+β)-N by ring,
      inverse_before_division N p q α β A z (q*B) P K hp, hA, hc]
    have hr := reduce_factor (N*P) q α β A₀ z C V L hV D hnD ⟨R,hR⟩
    rw [hr,hR, show D*z-V*(D*R)=D*(z-V*R) by ring, mul_dvd_mul_iff_left hnD]
  rw [line_second]
  constructor
  · rintro ⟨⟨z,hz⟩,hb⟩
    have haz : a=q*α+A*z := by linarith only [hz]
    obtain ⟨t,ht⟩ := (transform z).mp (haz ▸ hb)
    exact ⟨t, by linear_combination hz + A*ht⟩
  · rintro ⟨t,ht⟩
    let z := V*R+C*t
    have haz : a=q*α+A*z := by dsimp [z]; linear_combination ht
    exact ⟨⟨z, by linarith only [haz]⟩, haz.symm ▸ (transform z).mpr
      ⟨t, by dsimp [z]; ring⟩⟩

theorem gated_row {N p q A B D A₀ C α β P K V L a : ℤ}
    (hA : A=D*A₀) (hc : q*B=D*C) (hnD : D ≠ 0)
    (hp : p*P+(q*B)*K=1) (hV : A₀*V+C*L=1) :
    let gate := D ∣ N-p*q*(α+β)
    (A ∣ a-q*α ∧ ∃ b : ℤ, p*a+q*b=N ∧ B ∣ b-p*β) ↔
      gate ∧ ∃ R : ℤ, N*P-q*(α+β)=D*R ∧ A*C ∣ a-(q*α+A*V*R) := by
  dsimp only
  have hDA : D ∣ A := ⟨A₀,hA⟩
  have hDB : D ∣ q*B := ⟨C,hc⟩
  constructor
  · intro h
    have hg := row_gate hDA hDB h.1 h.2
    obtain ⟨R,hR⟩ := (gate_inverse hDB hp).mp hg
    exact ⟨hg,R,hR,(row_residue hA hc hnD hp hV hR).mp h⟩
  · rintro ⟨_,R,hR,h⟩
    exact (row_residue hA hc hnD hp hV hR).mpr h

def phase (c : ℕ) [NeZero c] (n : ℤ) : ℂ := stdAddChar (n:ZMod c)

private theorem phase_add (c : ℕ) [NeZero c] (x y : ℤ) :
    phase c (x+y)=phase c x*phase c y := by
  rw [phase, Int.cast_add, map_add_eq_mul]
  rfl

theorem phase_scale {A C : ℕ} [NeZero (A*C)] [NeZero C] (a : ℤ) :
    phase (A*C) ((A:ℤ)*a)=phase C a := by
  have hA : A ≠ 0 := fun h => NeZero.ne (A*C) (by simp [h])
  have ha : (A:ℂ) ≠ 0 := by exact_mod_cast hA
  have hc : (C:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne C
  unfold phase
  rw [stdAddChar_coe (N := A*C) ((A:ℤ)*a), stdAddChar_coe (N := C) a]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  congr 1
  field_simp

theorem reciprocal_eq {c : ℕ} [NeZero c] (p P K d : ℤ)
    (hp : p*P+(c:ℤ)*K=1) :
    phase c (d*P)=reciprocalPhase c d (p:ZMod c) := by
  have h : (p:ZMod c)*(P:ZMod c)=1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod c)) hp
  rw [reciprocalPhase, ite_eq_left (IsUnit.of_mul_eq_one _ h),
    ZMod.inv_eq_of_mul_eq_one c _ _ h,phase,Int.cast_mul]

theorem row_phase {A D C : ℕ} [NeZero (A*C)] [NeZero (D*C)] [NeZero C]
    (N p q α β P K V R h : ℤ) (hp : p*P+((D*C:ℕ):ℤ)*K=1)
    (hR : N*P-q*(α+β)=(D:ℤ)*R) :
    phase (A*C) (-h*(q*α+A*V*R)) =
      (phase (A*C) (-h*q*α)*phase (D*C) (h*V*q*(α+β))) *
      reciprocalPhase (D*C) (-h*N*V) (p:ZMod (D*C)) := by
  rw [show -h*(q*α+(A:ℤ)*V*R) = -h*q*α+(A:ℤ)*(-h*V*R) by ring,
    phase_add, phase_scale, ← phase_scale (A := D) (a := -h*V*R)]
  rw [show (D:ℤ)*(-h*V*R)=h*V*q*(α+β)+(-h*N*V)*P by
    linear_combination h*V*hR]
  rw [phase_add, reciprocal_eq p P K _ hp, ← mul_assoc]

theorem shared_shift_phase {q m r : ℕ} [NeZero (q*(m*r))] [NeZero (m*r)] [NeZero r]
    (a h V b t : ℤ) :
    phase (q*(m*r)) (-h*(a-q*(m*V*b*t))) =
      phase (q*(m*r)) (-h*a)*phase r (h*V*b*t) := by
  rw [show -h*(a-(q:ℤ)*((m:ℤ)*V*b*t)) =
    -h*a+(q:ℤ)*((m:ℤ)*(h*V*b*t)) by ring, phase_add, phase_scale, phase_scale]

end
end B33TagFrequency

end

section

namespace B33ZeroCompatibility

open B33OffShortShift B33CrossCount B33WindowTranslate

def labels (e f g : ℕ) : ℕ := e.lcm (f.lcm g)

def closeTags (G d e f g : ℕ) : Prop :=
  d.gcd e < G ∧ d.gcd f < G ∧ d.gcd g < G ∧
    e.gcd f < G ∧ e.gcd g < G ∧ f.gcd g < G

def compatible (N : ℤ) (p q d e f g : ℕ) (k : ℤ) : Prop :=
  ∃ x : Point, (p:ℤ)*x.1+q*x.2=N ∧ tagged p q d e f g x k

theorem labels_pos {e f g : ℕ} (he : 0 < e) (hf : 0 < f) (hg : 0 < g) :
    0 < labels e f g := (Nat.lcm_ne_zero he.ne' (Nat.lcm_ne_zero hf.ne' hg.ne')).bot_lt

theorem dvd_labels (e f g : ℕ) :
    e ∣ labels e f g ∧ f ∣ labels e f g ∧ g ∣ labels e f g :=
  ⟨Nat.dvd_lcm_left _ _,(Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _),
    (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)⟩

theorem labels_le {e f g U : ℕ} (he : e ≤ U) (hf : f ≤ U)
    (hg : g ≤ U) : labels e f g ≤ U^3 := by
  have le_lcm_mul (a b : ℕ) : a.lcm b ≤ a*b := by
    by_cases h : a*b=0
    · rcases Nat.mul_eq_zero.mp h with ha | hb
      · simp [ha]
      · simp [hb]
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.lcm_dvd_mul _ _)
  calc
    _ ≤ e*(f.lcm g) := le_lcm_mul _ _
    _ ≤ e*(f*g) := Nat.mul_le_mul_left _ (le_lcm_mul _ _)
    _ ≤ U*(U*U) := Nat.mul_le_mul he (Nat.mul_le_mul hf hg)
    _ = _ := by ring

theorem gcd_restore {d R t : ℕ} (ht : t ∣ R) : (d.gcd R).gcd t = d.gcd t := by
  rw [Nat.gcd_assoc, Nat.gcd_eq_right ht]

theorem closeTags_cofactor (G d e f g : ℕ) :
    closeTags G d e f g ↔ closeTags G (d.gcd (labels e f g)) e f g := by
  obtain ⟨he,hf,hg⟩ := dvd_labels e f g
  simp only [closeTags,gcd_restore he,gcd_restore hf,gcd_restore hg]

theorem shared_factor_le {G d e f g : ℕ}
    (hd : 0 < d)
    (h : closeTags G d e f g) : d.gcd (labels e f g) ≤ G^3 := by
  obtain ⟨hde,hdf,hdg,_,_,_⟩ := h
  let R := labels e f g
  have hR : R ∣ e*(f*g) := (Nat.lcm_dvd_mul _ _).trans
    (Nat.mul_dvd_mul_left _ (Nat.lcm_dvd_mul _ _))
  have h₀ : d.gcd R ∣ d.gcd (e*(f*g)) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hR)
  have h₁ : d.gcd (e*(f*g)) ∣ (d.gcd e)*(d.gcd (f*g)) := gcd_mul_dvd_mul_gcd _ _ _
  have h₂ : (d.gcd e)*(d.gcd (f*g)) ∣ (d.gcd e)*((d.gcd f)*(d.gcd g)) :=
    Nat.mul_dvd_mul_left _ (gcd_mul_dvd_mul_gcd _ _ _)
  have hp : 0 < (d.gcd e)*((d.gcd f)*(d.gcd g)) := by
    exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hd)
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hd) (Nat.gcd_pos_of_pos_left _ hd))
  exact (Nat.le_of_dvd hp (h₀.trans (h₁.trans h₂))).trans
    ((Nat.mul_le_mul hde.le (Nat.mul_le_mul hdf.le hdg.le)).trans_eq (by ring))

theorem compatible_cofactor {N : ℤ} {p q d e f g : ℕ} {k : ℤ}
    (hs : Squarefree d) (hqd : q.Coprime d) :
    compatible N p q d e f g k ↔ compatible N p q (d.gcd (labels e f g)) e f g k := by
  let R := labels e f g
  let r := d.gcd R
  let u := d/r
  have hrd : r ∣ d := Nat.gcd_dvd_left _ _
  have hrR : r ∣ R := Nat.gcd_dvd_right _ _
  have hru : r*u=d := Nat.mul_div_cancel' hrd
  have hud : u ∣ d := ⟨r,hru.symm.trans (Nat.mul_comm _ _)⟩
  have huR : u.Coprime R := Nat.coprime_div_gcd_of_squarefree hs
  have hur : u.Coprime r := huR.coprime_dvd_right hrR
  have huq : u.Coprime q := (hqd.coprime_dvd_right hud).symm
  constructor
  · rintro ⟨x,hx,hxd,hxe,hxf,hxg⟩
    exact ⟨x,hx,(by exact_mod_cast hrd : (r:ℤ) ∣ (d:ℤ)).trans hxd,hxe,hxf,hxg⟩
  · rintro ⟨x,hx,ht⟩
    have hqr := (huq.mul_right huR).symm
    have hbez := Nat.gcd_eq_gcd_ab (q*R) u
    rw [hqr.gcd_eq_one,Nat.cast_one,Nat.cast_mul] at hbez
    let s := (R:ℤ)*(- x.1 * Nat.gcdA (q*R) u)
    have hRs : (R:ℤ) ∣ s := dvd_mul_right _ _
    obtain ⟨he,hf,hg⟩ := dvd_labels e f g
    have hr' : (r:ℤ) ∣ s := (by exact_mod_cast hrR : (r:ℤ) ∣ (R:ℤ)).trans hRs
    have he' : (e:ℤ) ∣ s := (by exact_mod_cast he : (e:ℤ) ∣ (R:ℤ)).trans hRs
    have hf' : (f:ℤ) ∣ s := (by exact_mod_cast hf : (f:ℤ) ∣ (R:ℤ)).trans hRs
    have hg' : (g:ℤ) ∣ s := (by exact_mod_cast hg : (g:ℤ) ∣ (R:ℤ)).trans hRs
    have hs' := (transport p q r e f g x k k s hr' he'
      (by simpa using hf') (by simpa using hg')).mp ht
    refine ⟨step p q s x,(same_line p q x s).trans hx,?_,hs'.2.1,hs'.2.2.1,hs'.2.2.2⟩
    have hu : (u:ℤ) ∣ (step p q s x).1 := by
      refine ⟨x.1*Nat.gcdB (q*R) u,?_⟩
      dsimp [step,s]
      linear_combination x.1*hbez
    have hrA : r ∣ (step p q s x).1.natAbs := by
      simpa using (Int.natAbs_dvd_natAbs.mpr hs'.1)
    have huA : u ∣ (step p q s x).1.natAbs := by
      simpa using (Int.natAbs_dvd_natAbs.mpr hu)
    have := hur.symm.mul_dvd_of_dvd_of_dvd hrA huA
    rw [hru] at this
    simpa using (Int.natAbs_dvd_natAbs.mp (show (d:ℤ).natAbs ∣
      (step p q s x).1.natAbs by simpa using this))

end B33ZeroCompatibility

end

section

namespace B33FiniteWindow
open Finset AddChar ZMod
open scoped Classical
noncomputable section

private theorem residue_indicator {c : ℕ} [NeZero c] (x : ZMod c) :
    (if x=0 then (1:ℂ) else 0) = (c:ℂ)⁻¹*∑ h : ZMod c,stdAddChar (x*h) := by
  by_cases h : x=0
  · simp [h,ZMod.card,NeZero.ne c]
  · have hz : ∑ h : ZMod c,stdAddChar (x*h) = 0 :=
      sum_eq_zero_of_ne_one (isPrimitive_stdAddChar c h)
    simp [h,hz]

def transform {c : ℕ} [NeZero c] (A : Finset ℤ) (w : ℤ → ℂ) (h : ZMod c) :=
  ∑ a ∈ A,w a*stdAddChar ((a:ZMod c)*h)

theorem window_count {c : ℕ} [NeZero c] (A B : Finset ℤ) (w : ℤ → ℂ) (r : ZMod c) :
    (∑ a ∈ A,∑ b ∈ B,if (a:ZMod c)+(b:ZMod c)=r then w b else 0) =
      (c:ℂ)⁻¹*∑ h : ZMod c,stdAddChar (-r*h)*transform A (fun _ => 1) h*transform B w h := by
  have he (a b : ℤ) :
      (if (a:ZMod c)+(b:ZMod c)=r then w b else 0) =
        (c:ℂ)⁻¹*∑ h : ZMod c,stdAddChar (-r*h)*
          (stdAddChar ((a:ZMod c)*h)*(w b*stdAddChar ((b:ZMod c)*h))) := by
    have htest : ((a:ZMod c)+(b:ZMod c)=r) ↔ ((a:ZMod c)+(b:ZMod c)-r=0) :=
      sub_eq_zero.symm
    simp only [htest]
    rw [show (if (a:ZMod c)+(b:ZMod c)-r=0 then w b else 0) =
      (if (a:ZMod c)+(b:ZMod c)-r=0 then (1:ℂ) else 0)*w b by split_ifs <;> simp,
      residue_indicator,mul_assoc,sum_mul]
    apply congrArg (fun z : ℂ => (c:ℂ)⁻¹*z)
    apply sum_congr rfl
    intro h hh
    rw [sub_eq_add_neg,add_mul,add_mul,map_add_eq_mul,map_add_eq_mul]
    ring
  have ha (a : ℤ) :
      (∑ b ∈ B,if (a:ZMod c)+(b:ZMod c)=r then w b else 0) =
      (c:ℂ)⁻¹*∑ h : ZMod c,stdAddChar (-r*h)*
        (stdAddChar ((a:ZMod c)*h)*transform B w h) := by
    simp only [he,← mul_sum]
    apply congrArg (fun z : ℂ => (c:ℂ)⁻¹*z)
    rw [sum_comm]
    simp_rw [transform, mul_sum]
  simp only [ha,← mul_sum]
  apply congrArg (fun z : ℂ => (c:ℂ)⁻¹*z)
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  change (∑ a ∈ A,_) = stdAddChar (-r*h)*(∑ a ∈ A,1*stdAddChar ((a:ZMod c)*h))*transform B w h
  rw [mul_sum,sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

end
end B33FiniteWindow

end

section

namespace B33MovingWindow

open Finset

private theorem prefix_drop (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1)
    {l u : ℕ} (h : l ≤ u) :
    ‖(∑ i ∈ range u,z i)-(∑ i ∈ range l,z i)‖ ≤ (u : ℝ)-l := by
  rw [← sum_Ico_eq_sub z h]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Ico l u,(1 : ℝ) := sum_le_sum (fun i _ => hz i)
    _ = _ := by simp [Nat.card_Ico,Nat.cast_sub h]

private theorem interval_as_prefix (z : ℕ → ℂ) (l u : ℕ) :
    (∑ a ∈ Ico l u,z a) =
      (∑ a ∈ range (max l u),z a)-(∑ a ∈ range l,z a) := by
  by_cases h : l ≤ u
  · rw [max_eq_right h, sum_Ico_eq_sub z h]
  · have hu := le_of_not_ge h
    rw [max_eq_left hu,Ico_eq_empty_of_le hu,sum_empty,sub_self]

theorem interval_variation (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1)
    (lo hi : ℕ → ℕ) (hlo : Antitone lo) (hhi : Antitone hi) (P : ℕ) :
    let W := fun p => ∑ a ∈ Ico (lo p) (hi p), z a
    (∑ p ∈ range P, ‖W (p+1)-W p‖) ≤
      ((lo 0 : ℝ)-lo P) + ((max (lo 0) (hi 0) : ℝ)-max (lo P) (hi P)) := by
  dsimp only
  let h := fun p => max (lo p) (hi p)
  have hh : Antitone h := fun a b hab => max_le_max (hlo hab) (hhi hab)
  calc
    _ ≤ ∑ p ∈ range P,(((lo p : ℝ)-lo (p+1)) + ((h p : ℝ)-h (p+1))) := by
      apply sum_le_sum
      intro p hp
      rw [interval_as_prefix,interval_as_prefix]
      change ‖((∑ a ∈ range (h (p+1)),z a)-(∑ a ∈ range (lo (p+1)),z a))-
        ((∑ a ∈ range (h p),z a)-(∑ a ∈ range (lo p),z a))‖ ≤ _
      rw [show ((∑ a ∈ range (h (p+1)),z a)-(∑ a ∈ range (lo (p+1)),z a))-
        ((∑ a ∈ range (h p),z a)-(∑ a ∈ range (lo p),z a)) =
        (-( (∑ a ∈ range (h p),z a)-(∑ a ∈ range (h (p+1)),z a))) +
        ((∑ a ∈ range (lo p),z a)-(∑ a ∈ range (lo (p+1)),z a)) by abel]
      apply (norm_add_le _ _).trans
      rw [norm_neg,add_comm]
      exact add_le_add (prefix_drop z hz (hlo (Nat.le_succ _))) (prefix_drop z hz (hh (Nat.le_succ _)))
    _ = _ := by
      rw [sum_add_distrib, sum_range_sub' (fun p => (lo p : ℝ)),
        sum_range_sub' (fun p => (h p : ℝ))]
      simp [h]

theorem weighted_prefix (z w : ℕ → ℂ) (P : ℕ) (K : ℝ)
    (hz : ∀ j ≤ P, ‖∑ p ∈ range j, z p‖ ≤ K) :
    ‖∑ p ∈ range P, w p*z p‖ ≤ K*
      (‖w (P-1)‖+∑ p ∈ range (P-1),‖w (p+1)-w p‖) := by
  simp only [← smul_eq_mul]
  rw [sum_range_by_parts]
  simp only [smul_eq_mul]
  calc
    _ ≤ ‖w (P-1)*(∑ p ∈ range P,z p)‖ +
        ‖∑ i ∈ range (P-1),(w (i+1)-w i)*(∑ p ∈ range (i+1),z p)‖ := norm_sub_le _ _
    _ ≤ ‖w (P-1)‖*K + ∑ i ∈ range (P-1),‖w (i+1)-w i‖*K := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hz P le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hz (i+1) (by have h := mem_range.mp hi; omega)) (norm_nonneg _)
    _ = _ := by rw [← sum_mul,← add_mul,mul_comm]

theorem periodic_prefix (c P : ℕ) (z : ℕ → ℂ)
    (hz : ∀ j, z (j+c) = z j) :
    (∑ i ∈ range P,z i) =
      ((P/c : ℕ) : ℂ)*(∑ i ∈ range c,z i) + ∑ i ∈ range (P % c),z i := by
  have hshift (a b : ℕ) : z (a+b*c) = z a := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul,← add_assoc,hz,ih]
  have hblock (b : ℕ) :
      (∑ i ∈ range (b*c),z i) = (b : ℂ)*(∑ i ∈ range c,z i) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      congr 1
      exact sum_congr rfl (fun i _ => by rw [add_comm (b*c) i,hshift])
  calc
    _ = ∑ i ∈ range ((P/c)*c+P % c),z i := by
      have he : (P/c)*c+P % c = P := by simpa [mul_comm,add_comm] using Nat.mod_add_div P c
      rw [he]
    _ = _ := by
      rw [sum_range_add,hblock]
      congr 1
      exact sum_congr rfl (fun i _ => by rw [add_comm ((P/c)*c) i,hshift])

end B33MovingWindow

end

section

namespace B33WindowSmoothing

open Finset AddChar ZMod
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section

def uniform (c W : ℕ) [NeZero c] (h : ZMod c) : ℂ :=
  intervalFourier c 0 W h / (W:ℂ)

theorem uniform_zero {c W : ℕ} [NeZero c] (hW : 0 < W) :
    uniform c W 0 = 1 := by
  have hw : (W:ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  simp [uniform, intervalFourier, hw]

theorem uniform_decay {c W k : ℕ} [NeZero c] (hW : 0 < W) (hk : 0 < k)
    (hkc : k < c) (K : ℕ) :
    ‖uniform c W (k:ZMod c)^K‖ ≤
      (min 1 ((c:ℝ)/(2 * min (k:ℝ) ((c:ℝ)-k) * W)))^K := by
  have hw : (0:ℝ) < W := by exact_mod_cast hW
  have hc : (0:ℝ) < c := by exact_mod_cast NeZero.pos c
  have hmin : 0 < min (k:ℝ) ((c:ℝ)-k) := by
    apply lt_min
    · exact_mod_cast hk
    · exact sub_pos.mpr (by exact_mod_cast hkc)
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [le_min_iff]
  constructor
  · rw [uniform, norm_div, Complex.norm_natCast, div_le_iff₀ hw, one_mul]
    exact intervalFourier_norm_le_length 0 W (k:ZMod c)
  · rw [uniform, norm_div, Complex.norm_natCast]
    apply (le_div_iff₀ (by positivity :
      0 < 2 * min (k:ℝ) ((c:ℝ)-k) * W)).2
    rw [show ‖intervalFourier c 0 W (k:ZMod c)‖ / (W:ℝ) *
        (2*min (k:ℝ) ((c:ℝ)-k)*W) =
        ‖intervalFourier c 0 W (k:ZMod c)‖ * (2*min (k:ℝ) ((c:ℝ)-k)) by
          field_simp]
    have hlower := stdAddChar_sub_one_lower (q := c) k hkc.le
    have hupper := intervalFourier_norm_mul 0 W (k:ZMod c)
    have h := (mul_le_mul_of_nonneg_left hlower (norm_nonneg
      (intervalFourier c 0 W (k:ZMod c)))).trans
      (show ‖intervalFourier c 0 W (k:ZMod c)‖ *
          ((c:ℝ) * ‖stdAddChar (k:ZMod c)-1‖) ≤ (c:ℝ)*2 by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hupper hc.le)
    nlinarith only [h]

private theorem char_finset_sum {c : ℕ} [NeZero c] {ι : Type*} (s : Finset ι)
    (f : ι → ZMod c) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, map_add_eq_mul, ih]

theorem uniform_power {c : ℕ} [NeZero c] (W K : ℕ) (h : ZMod c) :
    uniform c W h ^ K =
      (∑ t : Fin K → Fin W, stdAddChar ((∑ i, ((t i).val : ZMod c))*h)) /
        ((W:ℂ)^K) := by
  classical
  have hmean : intervalFourier c 0 W h = ∑ u : Fin W, stdAddChar ((u.val:ZMod c)*h) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => stdAddChar ((j:ZMod c)*h))]
    simp [intervalFourier,mul_comm]
  rw [uniform, hmean, div_pow, Fintype.sum_pow]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [sum_mul, char_finset_sum]

theorem smoothed_count {c : ℕ} [NeZero c] (A : Finset ℤ) (W K : ℕ) (r : ZMod c) :
    (∑ t : Fin K → Fin W, ∑ a ∈ A,
      if (a:ZMod c)+(∑ i, ((t i).val:ZMod c))=r then (1:ℂ) else 0) / (W:ℂ)^K =
      (c:ℂ)⁻¹*∑ h : ZMod c,
        stdAddChar (-r*h)*B33FiniteWindow.transform A (fun _ => 1) h*uniform c W h^K := by
  classical
  have ht (t : Fin K → Fin W) :
      (∑ a ∈ A, if (a:ZMod c)+(∑ i, ((t i).val:ZMod c))=r then (1:ℂ) else 0) =
        (c:ℂ)⁻¹*∑ h : ZMod c,
          stdAddChar (-r*h)*B33FiniteWindow.transform A (fun _ => 1) h *
          stdAddChar ((∑ i, ((t i).val:ZMod c))*h) := by
    let offset : ℤ := ∑ i, ((t i).val:ℤ)
    have hoff : (offset:ZMod c) = ∑ i, ((t i).val:ZMod c) := by simp [offset]
    simpa only [sum_singleton, B33FiniteWindow.transform, one_mul, hoff] using
      B33FiniteWindow.window_count A {offset} (fun _ => 1) r
  simp_rw [ht, ← mul_sum]
  rw [sum_comm]
  simp_rw [← mul_sum, uniform_power, mul_div_assoc]
  rw [sum_div]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_div_assoc _ _ _)

theorem smoothed_moving_weight {c W k : ℕ} [NeZero c] (hW : 0 < W) (hk : 0 < k)
    (hkc : k < c) (K P : ℕ) (z : ℕ → ℂ) (lo hi : ℕ → ℕ)
    (hlo : Antitone lo) (hhi : Antitone hi) (B : ℝ)
    (hprefix : ∀ j ≤ P, ‖∑ p ∈ range j, z p‖ ≤ B) :
    let w := fun p => ∑ a ∈ Ico (lo p) (hi p), stdAddChar ((a:ZMod c)*(k:ZMod c))
    ‖∑ p ∈ range P,uniform c W (k:ZMod c)^K*w p*z p‖ ≤
      (min 1 ((c:ℝ)/(2 * min (k:ℝ) ((c:ℝ)-k) * W)))^K *
        (B*((((hi (P-1)-lo (P-1)):ℕ):ℝ) +
          (((lo 0:ℝ)-lo (P-1))+((max (lo 0) (hi 0):ℝ)-max (lo (P-1)) (hi (P-1)))))) := by
  dsimp only
  let char := fun a : ℕ => stdAddChar ((a:ZMod c)*(k:ZMod c))
  let w := fun p => ∑ a ∈ Ico (lo p) (hi p), char a
  have hw : ∀ a, ‖char a‖ ≤ 1 := fun a => (stdAddChar_norm _).le
  have hB : 0 ≤ B := by simpa using hprefix 0 (Nat.zero_le P)
  have hnorm : ‖w (P-1)‖ ≤ (((hi (P-1)-lo (P-1)):ℕ):ℝ) := by
    dsimp [w]
    apply (norm_sum_le _ _).trans
    simpa only [Nat.card_Ico, sum_const, nsmul_eq_mul, mul_one] using
      (sum_le_sum (fun a (ha : a ∈ Ico (lo (P-1)) (hi (P-1))) => hw a))
  have hvar := B33MovingWindow.interval_variation char hw lo hi hlo hhi (P-1)
  change ‖∑ p ∈ range P,uniform c W (k:ZMod c)^K*w p*z p‖ ≤ _
  simp_rw [mul_assoc]
  rw [← mul_sum, norm_mul]
  have hd := uniform_decay hW hk hkc K
  simp only [mul_assoc] at hd
  exact mul_le_mul hd
    ((B33MovingWindow.weighted_prefix z w P B hprefix).trans
      (mul_le_mul_of_nonneg_left (add_le_add hnorm hvar) hB))
    (norm_nonneg _) ((norm_nonneg _).trans hd)

end
end B33WindowSmoothing

end

section

namespace B33TaggedRowTransform

open Finset ZMod AddChar B33OffShortShift B33CrossCount B33WindowTranslate B33ZeroCompatibility
open scoped Classical
noncomputable section

def onRow (N : ℤ) (p q d e f g : ℕ) (k : ℤ) (a : ℤ) : Prop :=
  ∃ b : ℤ, (p:ℤ)*a+q*b=N ∧ tagged p q d e f g (a,b) k

private theorem row_shift {N : ℤ} {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q)
    {x y : Point} (hx : (p:ℤ)*x.1+q*x.2=N) (hy : (p:ℤ)*y.1+q*y.2=N) :
    ∃ t : ℤ, y = step p q t x := by
  have h := Nat.gcd_eq_gcd_ab p q
  rw [hpq.gcd_eq_one,Nat.cast_one] at h
  let t := (y.1-x.1)*Nat.gcdB p q-(y.2-x.2)*Nat.gcdA p q
  have h₁ : y.1=x.1+(q:ℤ)*t := by
    dsimp [t]
    linear_combination (y.1-x.1)*h + Nat.gcdA p q*(hy-hx)
  have h₂ : y.2=x.2-(p:ℤ)*t := by
    apply mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0)
    linear_combination hy-hx-(p:ℤ)*h₁
  exact ⟨t,Prod.ext h₁ h₂⟩

private theorem cancel_tag {m c : ℕ} (h : c.Coprime m) {t : ℤ}
    (ht : (m:ℤ) ∣ (c:ℤ)*t) : (m:ℤ) ∣ t := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at ht
  exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using
    (h.symm.dvd_mul_left.mp ht))

private theorem tagged_shift {p q d e f g : ℕ} {x : Point} {k t : ℤ}
    (hqd : q.Coprime d) (hqf : q.Coprime f) (hpe : p.Coprime e) (hpg : p.Coprime g)
    (hx : tagged p q d e f g x k) :
    tagged p q d e f g (step p q t x) k ↔
      ((d.lcm (labels e f g):ℕ):ℤ) ∣ t := by
  rw [show (((d.lcm (labels e f g):ℕ):ℤ) ∣ t) ↔
      (d:ℤ) ∣ t ∧ (e:ℤ) ∣ t ∧ (f:ℤ) ∣ t ∧ (g:ℤ) ∣ t by
    simp only [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,labels,Nat.lcm_dvd_iff]]
  constructor
  · intro hy
    have hd := dvd_sub hy.1 hx.1
    have he := dvd_sub hx.2.1 hy.2.1
    have hf := dvd_sub hy.2.2.1 hx.2.2.1
    have hg := dvd_sub hx.2.2.2 hy.2.2.2
    simp only [step] at hd he hf hg
    exact ⟨cancel_tag hqd (by convert hd using 1; ring),
      cancel_tag hpe (by convert he using 1; ring),
      cancel_tag hqf (by convert hf using 1; ring),
      cancel_tag hpg (by convert hg using 1; ring)⟩
  · rintro ⟨hd,he,hf,hg⟩
    exact (transport p q d e f g x k k t hd he (by simpa using hf) (by simpa using hg)).mp hx

theorem onRow_residue {N : ℤ} {p q d e f g : ℕ} {k : ℤ} {x : Point} (a : ℤ)
    (hq : 0 < q) (hpq : p.Coprime q) (hqd : q.Coprime d) (hqf : q.Coprime f)
    (hpe : p.Coprime e) (hpg : p.Coprime g) (hx : (p:ℤ)*x.1+q*x.2=N)
    (ht : tagged p q d e f g x k) :
    onRow N p q d e f g k a ↔ ((q*(d.lcm (labels e f g)):ℕ):ℤ) ∣ a-x.1 := by
  rw [Nat.cast_mul]
  let M := d.lcm (labels e f g)
  constructor
  · rintro ⟨b,hb,hTb⟩
    obtain ⟨t,he⟩ := row_shift hq hpq hx (y := (a,b)) hb
    rw [he] at hTb
    obtain ⟨s,hs⟩ := (tagged_shift hqd hqf hpe hpg ht).mp hTb
    have ha := congrArg Prod.fst he
    refine ⟨s,?_⟩
    dsimp [step] at ha
    change a-x.1=(q:ℤ)*M*s
    linear_combination ha+q*hs
  · rintro ⟨s,hs⟩
    let t := (M:ℤ)*s
    have ha : (step p q t x).1=a := by
      dsimp [step,t,M]
      linear_combination -hs
    refine ⟨(step p q t x).2,?_⟩
    have hrow := (same_line p q x t).trans hx
    have htag := (tagged_shift hqd hqf hpe hpg ht).mpr (dvd_mul_right (M:ℤ) s)
    simpa only [Prod.mk.eta,ha] using
      (show (p:ℤ)*(step p q t x).1+q*(step p q t x).2=N ∧
        tagged p q d e f g ((step p q t x).1,(step p q t x).2) k from ⟨hrow,htag⟩)

def smoothRow (N : ℤ) (p q d e f g : ℕ) (k : ℤ) (A : Finset ℤ) (W K : ℕ) : ℂ :=
  (∑ t : Fin K → Fin W,∑ a ∈ A,
    if onRow N p q d e f g k (a+∑ i,((t i).val:ℤ)) then (1:ℂ) else 0) / (W:ℂ)^K

theorem smoothRow_fourier {N : ℤ} {p q d e f g : ℕ} {k : ℤ} {x : Point}
    (A : Finset ℤ) (W K : ℕ)
    (hq : 0 < q) (hpq : p.Coprime q) (hqd : q.Coprime d) (hqf : q.Coprime f)
    (hpe : p.Coprime e) (hpg : p.Coprime g) (hx : (p:ℤ)*x.1+q*x.2=N)
    (ht : tagged p q d e f g x k) [NeZero (q*(d.lcm (labels e f g)))] :
    let c := q*(d.lcm (labels e f g))
    smoothRow N p q d e f g k A W K =
      (c:ℂ)⁻¹*∑ h : ZMod c,
        stdAddChar (-(x.1:ZMod c)*h)*B33FiniteWindow.transform A (fun _ => 1) h*
          B33WindowSmoothing.uniform c W h^K := by
  dsimp only
  let c := q*(d.lcm (labels e f g))
  have he (a : ℤ) :
      onRow N p q d e f g k a ↔ (a:ZMod c)=(x.1:ZMod c) := by
    rw [onRow_residue a hq hpq hqd hqf hpe hpg hx ht,← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub,sub_eq_zero]
  unfold smoothRow
  simp_rw [he,Int.cast_add,Int.cast_sum,Int.cast_natCast]
  exact B33WindowSmoothing.smoothed_count A W K (x.1:ZMod c)

theorem zero_mode {c W : ℕ} [NeZero c] (hW : 0 < W) (K : ℕ) (A : Finset ℤ) (r : ZMod c) :
    (c:ℂ)⁻¹*(stdAddChar (-r*(0:ZMod c))*B33FiniteWindow.transform A (fun _ => 1) (0:ZMod c)*
      B33WindowSmoothing.uniform c W 0^K) = (A.card:ℂ)/c := by
  simp [B33FiniteWindow.transform,B33WindowSmoothing.uniform_zero (c := c) hW,div_eq_mul_inv,mul_comm]

theorem marker_coprime {N k : ℤ} {p q m : ℕ} {x : Point}
    (hp : p.Coprime N.natAbs) (hx : (p:ℤ)*x.1+q*x.2=N)
    (hm : (m:ℤ) ∣ x.2-p*k) : p.Coprime m := by
  let g := p.gcd m
  have hgp : g ∣ p := Nat.gcd_dvd_left _ _
  have hgm : g ∣ m := Nat.gcd_dvd_right _ _
  have h₁ : (g:ℤ) ∣ (p:ℤ)*(x.1+q*k) := dvd_mul_of_dvd_left (by exact_mod_cast hgp) _
  have h₂ : (g:ℤ) ∣ (q:ℤ)*(x.2-p*k) :=
    dvd_mul_of_dvd_right ((by exact_mod_cast hgm : (g:ℤ) ∣ (m:ℤ)).trans hm) _
  have hn : (g:ℤ) ∣ N := by
    rw [←hx,show (p:ℤ)*x.1+q*x.2=p*(x.1+q*k)+q*(x.2-p*k) by ring]
    exact dvd_add h₁ h₂
  have hgn : g ∣ N.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hn
  exact Nat.dvd_one.mp (hp.gcd_eq_one ▸ Nat.dvd_gcd hgp hgn)

theorem smoothRow_split {N : ℤ} {p q d e f g : ℕ} {k : ℤ} {x : Point}
    (A : Finset ℤ) (W K : ℕ) (hW : 0 < W)
    (hq : 0 < q) (hpq : p.Coprime q) (hqd : q.Coprime d) (hqf : q.Coprime f)
    (hpN : p.Coprime N.natAbs) (hx : (p:ℤ)*x.1+q*x.2=N)
    (ht : tagged p q d e f g x k) [NeZero (q*(d.lcm (labels e f g)))] :
    let c := q*(d.lcm (labels e f g))
    smoothRow N p q d e f g k A W K = (A.card:ℂ)/c +
      (c:ℂ)⁻¹*∑ h ∈ (univ : Finset (ZMod c)).erase 0,
        stdAddChar (-(x.1:ZMod c)*h)*B33FiniteWindow.transform A (fun _ => 1) h*
          B33WindowSmoothing.uniform c W h^K := by
  dsimp only
  have hpe : p.Coprime e := marker_coprime (k := 0) hpN hx (by simpa using ht.2.1)
  have hpg : p.Coprime g := marker_coprime hpN hx ht.2.2.2
  rw [smoothRow_fourier A W K hq hpq hqd hqf hpe hpg hx ht]
  let c := q*(d.lcm (labels e f g))
  let φ := fun h : ZMod c =>
    stdAddChar (-(x.1:ZMod c)*h)*B33FiniteWindow.transform A (fun _ => 1) h*
      B33WindowSmoothing.uniform c W h^K
  change (c:ℂ)⁻¹*(∑ h : ZMod c,φ h) = (A.card:ℂ)/c+(c:ℂ)⁻¹*∑ h ∈ univ.erase 0,φ h
  rw [← add_sum_erase univ φ (mem_univ (0:ZMod c)),mul_add]
  exact congrArg (fun z : ℂ => z+(c:ℂ)⁻¹*∑ h ∈ univ.erase 0,φ h) (zero_mode hW K A (x.1:ZMod c))

theorem smoothRow_incompatible {N : ℤ} {p q d e f g : ℕ} {k : ℤ}
    (A : Finset ℤ) (W K : ℕ) (ht : ¬compatible N p q d e f g k) :
    smoothRow N p q d e f g k A W K=0 := by
  have he (a : ℤ) : ¬onRow N p q d e f g k a := fun ⟨b,hb,htag⟩ => ht ⟨(a,b),hb,htag⟩
  simp [smoothRow,he]

end
end B33TaggedRowTransform

end

section

namespace B33LargeTagLocalization

open B33WindowTranslate B33ZeroCompatibility B33TaggedRowTransform

private theorem gcd_cast_dvd {d e : ℕ} {a b : ℤ} (ha : (d:ℤ) ∣ a) (hb : (e:ℤ) ∣ b) :
    ((d.gcd e:ℕ):ℤ) ∣ a ∧ ((d.gcd e:ℕ):ℤ) ∣ b := by
  have hd : ((d.gcd e:ℕ):ℤ) ∣ (d:ℤ) := by exact_mod_cast Nat.gcd_dvd_left d e
  have he : ((d.gcd e:ℕ):ℤ) ∣ (e:ℤ) := by exact_mod_cast Nat.gcd_dvd_right d e
  exact ⟨hd.trans ha,he.trans hb⟩

private theorem cancel_marker {p s : ℕ} (hp : p.Coprime s) {k : ℤ} (hk : (s:ℤ) ∣ (p:ℤ)*k) :
    (s:ℤ) ∣ k := by
  have hd := Int.natAbs_dvd_natAbs.mpr hk
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at hd
  exact Int.natAbs_dvd_natAbs.mp (by
    simpa only [Int.natAbs_natCast] using hp.symm.dvd_mul_left.mp hd)

theorem large_tag_support {N a b k : ℤ} {p q U G d e f g : ℕ}
    (hpN : p.Coprime N.natAbs) (hqU : ∀ j, 0 < j → j ≤ U → q.Coprime j)
    (hd₀ : 0 < d) (hf₀ : 0 < f) (hdU : d ≤ U) (hfU : f ≤ U)
    (hrow : (p:ℤ)*a+q*b=N) (ht : tagged p q d e f g (a,b) k)
    (hbad : ¬ closeTags G d e f g) :
    ∃ s : ℕ, G ≤ s ∧
      (((s:ℤ) ∣ a ∨ (s:ℤ) ∣ a+q*k) ∧ q.Coprime s ∨
       ((s:ℤ) ∣ b ∨ (s:ℤ) ∣ b-p*k) ∧ p.Coprime s) ∧
      ((s:ℤ) ∣ k ∨ (s:ℤ) ∣ N ∨ (s:ℤ) ∣ N-(p:ℤ)*q*k ∨ (s:ℤ) ∣ N+(p:ℤ)*q*k) := by
  obtain ⟨hd,he,hf,hg⟩ := ht
  change (d:ℤ) ∣ a at hd
  change (e:ℤ) ∣ b at he
  change (f:ℤ) ∣ a+q*k at hf
  change (g:ℤ) ∣ b-p*k at hg
  have hq_d := hqU d hd₀ hdU
  have hq_f := hqU f hf₀ hfU
  have hp_e : p.Coprime e := marker_coprime (k := 0) hpN (x := (a,b)) hrow
    (by simpa using he)
  have hshift : (p:ℤ)*(a+q*k)+q*(b-p*k)=N := by linear_combination hrow
  have cut (s : ℕ) {u v : ℤ} (hu : (s:ℤ) ∣ u) (hv : (s:ℤ) ∣ v) :
      (s:ℤ) ∣ (p:ℤ)*u+q*v :=
    dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  have hclose : G ≤ d.gcd e ∨ G ≤ d.gcd f ∨ G ≤ d.gcd g ∨
      G ≤ e.gcd f ∨ G ≤ e.gcd g ∨ G ≤ f.gcd g := by
    by_contra! h
    exact hbad h
  rcases hclose with hde | hdf | hdg | hef | heg | hfg
  · obtain ⟨ha,hb⟩ := gcd_cast_dvd hd he
    exact ⟨d.gcd e,hde,Or.inl ⟨Or.inl ha,hq_d.coprime_dvd_right (Nat.gcd_dvd_left _ _)⟩,
      Or.inr (Or.inl (hrow ▸ cut (d.gcd e) ha hb))⟩
  · obtain ⟨ha,ha'⟩ := gcd_cast_dvd hd hf
    have hcop := hq_d.coprime_dvd_right (Nat.gcd_dvd_left d f)
    have hh := dvd_sub ha' ha
    rw [add_sub_cancel_left] at hh
    exact ⟨d.gcd f,hdf,Or.inl ⟨Or.inl ha,hcop⟩,Or.inl (cancel_marker hcop hh)⟩
  · obtain ⟨ha,hb'⟩ := gcd_cast_dvd hd hg
    have hh := cut (d.gcd g) ha hb'
    rw [show (p:ℤ)*a+q*(b-p*k)=N-(p:ℤ)*q*k by linear_combination hrow] at hh
    exact ⟨d.gcd g,hdg,Or.inl ⟨Or.inl ha,hq_d.coprime_dvd_right (Nat.gcd_dvd_left _ _)⟩,
      Or.inr (Or.inr (Or.inl hh))⟩
  · obtain ⟨hb,ha'⟩ := gcd_cast_dvd he hf
    have hh := cut (e.gcd f) ha' hb
    rw [show (p:ℤ)*(a+q*k)+q*b=N+(p:ℤ)*q*k by linear_combination hrow] at hh
    exact ⟨e.gcd f,hef,Or.inl ⟨Or.inr ha',hq_f.coprime_dvd_right (Nat.gcd_dvd_right _ _)⟩,
      Or.inr (Or.inr (Or.inr hh))⟩
  · obtain ⟨hb,hb'⟩ := gcd_cast_dvd he hg
    have hcop := hp_e.coprime_dvd_right (Nat.gcd_dvd_left e g)
    have hh := dvd_sub hb hb'
    rw [sub_sub_cancel] at hh
    exact ⟨e.gcd g,heg,Or.inr ⟨Or.inl hb,hcop⟩,Or.inl (cancel_marker hcop hh)⟩
  · obtain ⟨ha',hb'⟩ := gcd_cast_dvd hf hg
    exact ⟨f.gcd g,hfg,Or.inl ⟨Or.inr ha',hq_f.coprime_dvd_right (Nat.gcd_dvd_left _ _)⟩,
      Or.inr (Or.inl (hshift ▸ cut (f.gcd g) ha' hb'))⟩

theorem along_row {N a b a₀ b₀ : ℤ} {p q : ℕ} (hpq : p.Coprime q)
    (h : (p:ℤ)*a+q*b=N) (h₀ : (p:ℤ)*a₀+q*b₀=N) :
    ∃ t : ℤ, a-a₀=(q:ℤ)*t ∧ b-b₀=-(p:ℤ)*t := by
  have hg := Nat.gcd_eq_gcd_ab p q
  rw [hpq.gcd_eq_one,Nat.cast_one] at hg
  let t := (a-a₀)*Nat.gcdB p q-(b-b₀)*Nat.gcdA p q
  refine ⟨t,?_,?_⟩
  · dsimp [t]
    linear_combination (a-a₀)*hg + Nat.gcdA p q*(h-h₀)
  · dsimp [t]
    linear_combination (b-b₀)*hg + Nat.gcdB p q*(h-h₀)

theorem constrained_spacing {N a b a₀ b₀ : ℤ} {p q s : ℕ} (hpq : p.Coprime q)
    (h : (p:ℤ)*a+q*b=N) (h₀ : (p:ℤ)*a₀+q*b₀=N)
    (hs : ((s:ℤ) ∣ a-a₀) ∧ q.Coprime s ∨ ((s:ℤ) ∣ b-b₀) ∧ p.Coprime s) :
    ((q*s:ℕ):ℤ) ∣ a-a₀ := by
  obtain ⟨t,ht,ht'⟩ := along_row hpq h h₀
  have hst : (s:ℤ) ∣ t := by
    rcases hs with ⟨ha,hc⟩ | ⟨hb,hc⟩
    · rw [ht] at ha
      exact cancel_marker hc ha
    · rw [ht',neg_mul,Int.dvd_neg] at hb
      exact cancel_marker hc hb
  obtain ⟨u,hu⟩ := hst
  refine ⟨u,?_⟩
  rw [ht,hu,Nat.cast_mul,mul_assoc]

end B33LargeTagLocalization

end

section

namespace B33SmoothingEdges

open Finset
open scoped Classical
noncomputable section

theorem residue_count_le (l : ℤ) (t : ℕ) (r : ℤ) {q : ℕ} (hq : 0 < q) :
    ({a ∈ Ico l (l+(t:ℤ)) | a ≡ r [ZMOD (q:ℤ)]}.card:ℝ) ≤ (t:ℝ)/q+1 := by
  have he : Ico l (l+(t:ℤ)) = Ioc (l-1) (l+(t:ℤ)-1) := by
    ext a
    simp only [mem_Ico,mem_Ioc]
    omega
  rw [he]
  change (B33LatticeCount.apCount (l-1) (l+(t:ℤ)-1) r q:ℝ) ≤ _
  have hb := B33BoxDensity.apCount_sharp (l := l-1) (h := l+(t:ℤ)-1) (r := r)
    (u := ((l-1:ℤ):ℝ)) (v := ((l+(t:ℤ)-1:ℤ):ℝ)) hq (by constructor <;> linarith)
    (by constructor <;> linarith)
  rw [show ((l+(t:ℤ)-1:ℤ):ℝ)-((l-1:ℤ):ℝ)=(t:ℝ) by push_cast; ring,
    max_eq_left (by positivity : 0 ≤ (t:ℝ)/(q:ℝ))] at hb
  linarith only [(abs_le.mp hb).2]

private theorem sum_interval_le (w : ℤ → ℂ) (l r : ℤ) (t : ℕ) {q : ℕ} (hq : 0 < q)
    {B : ℝ} (hB : 0 ≤ B) (hs : ∀ a, ¬ a ≡ r [ZMOD (q:ℤ)] → w a = 0)
    (hw : ∀ a ∈ Ico l (l+(t:ℤ)), ‖w a‖ ≤ B) :
    ‖∑ a ∈ Ico l (l+(t:ℤ)), w a‖ ≤ ((t:ℝ)/q+1)*B := by
  let S := (Ico l (l+(t:ℤ))).filter (fun a => a ≡ r [ZMOD (q:ℤ)])
  have he : (∑ a ∈ S, w a) = ∑ a ∈ Ico l (l+(t:ℤ)), w a :=
    Finset.sum_subset (filter_subset _ _) (fun a ha hna => hs a (fun h =>
      hna (mem_filter.mpr ⟨ha,h⟩)))
  rw [← he]
  calc
    _ ≤ ∑ a ∈ S, ‖w a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ S, B := sum_le_sum (fun a ha => hw a (mem_filter.mp ha).1)
    _ = (S.card:ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (residue_count_le l t r hq) hB

private theorem split_interval (w : ℤ → ℂ) {l m h : ℤ} (hlm : l ≤ m) (hmh : m ≤ h) :
    (∑ a ∈ Ico l m, w a)+(∑ a ∈ Ico m h, w a)=∑ a ∈ Ico l h, w a := by
  rw [←sum_union (Ico_disjoint_Ico_consecutive l m h),Ico_union_Ico_eq_Ico hlm hmh]

theorem shift_error (w : ℤ → ℂ) {l h r : ℤ} (hlh : l ≤ h) (t : ℕ) {q : ℕ} (hq : 0 < q)
    {B : ℝ} (hB : 0 ≤ B) (hs : ∀ a, ¬ a ≡ r [ZMOD (q:ℤ)] → w a = 0)
    (hw : ∀ a ∈ Ico l (h+(t:ℤ)), ‖w a‖ ≤ B) :
    ‖(∑ a ∈ Ico l h, w (a+t))-(∑ a ∈ Ico l h, w a)‖ ≤ 2*((t:ℝ)/q+1)*B := by
  have ht : (0:ℤ) ≤ t := by positivity
  have he : (∑ a ∈ Ico l h, w (a+t)) = ∑ a ∈ Ico (l+(t:ℤ)) (h+(t:ℤ)), w a := by
    apply sum_bij (fun a _ => a+(t:ℤ))
    · intro a ha
      obtain ⟨ha₁,ha₂⟩ := mem_Ico.mp ha
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro a ha b hb hab
      omega
    · intro a ha
      obtain ⟨ha₁,ha₂⟩ := mem_Ico.mp ha
      exact ⟨a-(t:ℤ),mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro a ha
      rfl
  have hd := split_interval w (m := h) hlh (show h ≤ h+(t:ℤ) by omega)
  have hu := split_interval w (m := l+(t:ℤ)) (show l ≤ l+(t:ℤ) by omega)
    (show l+(t:ℤ) ≤ h+(t:ℤ) by omega)
  rw [he,show (∑ a ∈ Ico (l+(t:ℤ)) (h+(t:ℤ)), w a)-(∑ a ∈ Ico l h, w a) =
    (∑ a ∈ Ico h (h+(t:ℤ)), w a)-(∑ a ∈ Ico l (l+(t:ℤ)), w a) by linear_combination hu-hd]
  apply (norm_sub_le _ _).trans
  have hr := sum_interval_le w h r t hq hB hs (fun a ha => hw a
    (mem_Ico.mpr ⟨hlh.trans (mem_Ico.mp ha).1,(mem_Ico.mp ha).2⟩))
  have hl := sum_interval_le w l r t hq hB hs (fun a ha => hw a
    (mem_Ico.mpr ⟨(mem_Ico.mp ha).1,(mem_Ico.mp ha).2.trans_le (by omega)⟩))
  linarith only [hr,hl]

theorem average_error (w : ℤ → ℂ) {l h r : ℤ} (hlh : l ≤ h) {W : ℕ} (hW : 0 < W) (K : ℕ)
    {q : ℕ} (hq : 0 < q) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ a, ¬ a ≡ r [ZMOD (q:ℤ)] → w a = 0)
    (hw : ∀ a ∈ Ico l (h+(K:ℤ)*W), ‖w a‖ ≤ B) :
    ‖(∑ u : Fin K → Fin W, ∑ a ∈ Ico l h, w (a+∑ i,((u i).val:ℤ)))/(W:ℂ)^K -
      ∑ a ∈ Ico l h, w a‖ ≤ 2*((K:ℝ)*W/q+1)*B := by
  let weight := fun u : Fin K → Fin W => ∑ a ∈ Ico l h, w (a+∑ i,((u i).val:ℤ))
  let z := ∑ a ∈ Ico l h, w a
  let D := 2*((K:ℝ)*W/q+1)*B
  have hWℂ : (W:ℂ)^K ≠ 0 := pow_ne_zero _ (by exact_mod_cast hW.ne')
  have hcard : Fintype.card (Fin K → Fin W) = W^K := by simp
  have hc (u : Fin K → Fin W) : ‖weight u-z‖ ≤ D := by
    let t := ∑ i : Fin K, (u i).val
    have ht : t ≤ K*W := by
      calc
        _ ≤ ∑ _i : Fin K, W := sum_le_sum (fun i _ => (u i).isLt.le)
        _ = K*W := by simp
    have htz : (t:ℤ) ≤ (K:ℤ)*W := by exact_mod_cast ht
    have htr : (t:ℝ) ≤ (K:ℝ)*W := by exact_mod_cast ht
    have he : (t:ℤ) = ∑ i : Fin K, ((u i).val:ℤ) := by simp [t]
    rw [show weight u = (∑ a ∈ Ico l h, w (a+t)) by dsimp only [weight]; rw [he]]
    apply (shift_error w hlh t hq hB hs (fun a ha => hw a
      (mem_Ico.mpr ⟨(mem_Ico.mp ha).1,(mem_Ico.mp ha).2.trans_le (by omega)⟩))).trans
    dsimp only [D]
    gcongr
  change ‖(∑ u, weight u)/(W:ℂ)^K-z‖ ≤ D
  rw [show (∑ u, weight u)/(W:ℂ)^K-z =
      (∑ u, (weight u-z))/(W:ℂ)^K by
    rw [sum_sub_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,Nat.cast_pow]
    field_simp]
  rw [norm_div,norm_pow,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0 < (W:ℝ)^K)).2
  calc
    _ ≤ ∑ u, ‖weight u-z‖ := norm_sum_le _ _
    _ ≤ ∑ _u : Fin K → Fin W, D := sum_le_sum (fun u _ => hc u)
    _ = _ := by rw [sum_const,card_univ,hcard,nsmul_eq_mul,Nat.cast_pow,mul_comm]

end
end B33SmoothingEdges

end

section

namespace B33LargeTagCount

open Finset B33LargeTagLocalization
open scoped Classical
noncomputable section

def candidates (N k : ℤ) (p q G : ℕ) : Finset ℕ :=
  (k.natAbs.divisors ∪ N.natAbs.divisors ∪
    (N-(p:ℤ)*q*k).natAbs.divisors ∪ (N+(p:ℤ)*q*k).natAbs.divisors).filter (fun s => G ≤ s)

theorem candidates_card (N k : ℤ) (p q G : ℕ) :
    (candidates N k p q G).card ≤ k.natAbs.divisors.card+N.natAbs.divisors.card+
      (N-(p:ℤ)*q*k).natAbs.divisors.card+(N+(p:ℤ)*q*k).natAbs.divisors.card := by
  calc
    _ ≤ _ := card_filter_le _ _
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)

theorem mem_candidates {N k : ℤ} {p q G s : ℕ} (hs : G ≤ s)
    (hk : k ≠ 0) (hn : N ≠ 0) (hm : N-(p:ℤ)*q*k ≠ 0) (hp : N+(p:ℤ)*q*k ≠ 0)
    (h : (s:ℤ) ∣ k ∨ (s:ℤ) ∣ N ∨ (s:ℤ) ∣ N-(p:ℤ)*q*k ∨ (s:ℤ) ∣ N+(p:ℤ)*q*k) :
    s ∈ candidates N k p q G := by
  have hdiv {v : ℤ} (hv : v ≠ 0) (hd : (s:ℤ) ∣ v) : s ∈ v.natAbs.divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨?_,fun h => hv (Int.natAbs_eq_zero.mp h)⟩
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  apply mem_filter.mpr
  refine ⟨?_,hs⟩
  simp only [mem_union]
  rcases h with h|h|h|h
  · exact Or.inl (Or.inl (Or.inl (hdiv hk h)))
  · exact Or.inl (Or.inl (Or.inr (hdiv hn h)))
  · exact Or.inl (Or.inr (hdiv hm h))
  · exact Or.inr (hdiv hp h)

private theorem class_card {l : ℤ} {T m : ℕ} {A : Finset ℤ} (hm : 0 < m)
    (hA : A ⊆ Ico l (l+(T:ℤ)))
    (hD : ∀ a ∈ A, ∀ b ∈ A, (m:ℤ) ∣ a-b) :
    (A.card:ℝ) ≤ (T:ℝ)/m+1 := by
  by_cases ha : A.Nonempty
  · obtain ⟨r,hr⟩ := ha
    refine (show (A.card:ℝ) ≤ ((Ico l (l+(T:ℤ))).filter
      (fun a => a ≡ r [ZMOD (m:ℤ)])).card by
        exact_mod_cast (card_le_card (fun a ha => mem_filter.mpr ⟨hA ha,
          Int.modEq_iff_dvd.mpr (hD r hr a ha)⟩))).trans
      (B33SmoothingEdges.residue_count_le l T r hm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
    positivity

def badLine (N k : ℤ) (p q s : ℕ) (a : ℤ) : Prop :=
  ∃ b : ℤ, (p:ℤ)*a+q*b=N ∧
    (((s:ℤ) ∣ a ∨ (s:ℤ) ∣ a+q*k) ∧ q.Coprime s ∨
      ((s:ℤ) ∣ b ∨ (s:ℤ) ∣ b-p*k) ∧ p.Coprime s)

theorem badLine_card (N k l : ℤ) (p q s T : ℕ) (hq : 0 < q) (hs : 0 < s)
    (hpq : p.Coprime q) :
    (((Ico l (l+(T:ℤ))).filter (badLine N k p q s)).card:ℝ) ≤
      4*((T:ℝ)/((q:ℝ)*s)+1) := by
  let I := Ico l (l+(T:ℤ))
  let A := fun c : ℤ => I.filter (fun a =>
    ∃ b : ℤ, (p:ℤ)*a+q*b=N ∧ (s:ℤ) ∣ a+c)
  let B := fun c : ℤ => I.filter (fun a =>
    ∃ b : ℤ, (p:ℤ)*a+q*b=N ∧ (s:ℤ) ∣ b+c)
  have hA (c : ℤ) (hc : q.Coprime s) : ((A c).card:ℝ) ≤ (T:ℝ)/((q:ℝ)*s)+1 := by
    rw [←Nat.cast_mul]
    apply class_card (Nat.mul_pos hq hs) (filter_subset _ _)
    intro a ha a' ha'
    obtain ⟨b,hb,hd⟩ := (mem_filter.mp ha).2
    obtain ⟨b',hb',hd'⟩ := (mem_filter.mp ha').2
    exact constrained_spacing hpq hb hb' (Or.inl ⟨by simpa only [add_sub_add_right_eq_sub] using dvd_sub hd hd',hc⟩)
  have hB (c : ℤ) (hc : p.Coprime s) : ((B c).card:ℝ) ≤ (T:ℝ)/((q:ℝ)*s)+1 := by
    rw [←Nat.cast_mul]
    apply class_card (Nat.mul_pos hq hs) (filter_subset _ _)
    intro a ha a' ha'
    obtain ⟨b,hb,hd⟩ := (mem_filter.mp ha).2
    obtain ⟨b',hb',hd'⟩ := (mem_filter.mp ha').2
    exact constrained_spacing hpq hb hb' (Or.inr ⟨by simpa only [add_sub_add_right_eq_sub] using dvd_sub hd hd',hc⟩)
  let A₀ := if q.Coprime s then A 0 else ∅
  let A₁ := if q.Coprime s then A (q*k) else ∅
  let B₀ := if p.Coprime s then B 0 else ∅
  let B₁ := if p.Coprime s then B (-(p*k)) else ∅
  have hsub : (I.filter (badLine N k p q s)) ⊆ A₀ ∪ A₁ ∪ B₀ ∪ B₁ := by
    intro a ha
    obtain ⟨haI,b,hb,hc⟩ := mem_filter.mp ha
    rcases hc with ⟨hd|hd,hcp⟩ | ⟨hd|hd,hcp⟩
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_left
      change a ∈ (if q.Coprime s then A 0 else ∅)
      rw [ite_eq_left hcp]
      exact mem_filter.mpr ⟨haI,b,hb,by simpa only [add_zero] using hd⟩
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_right
      change a ∈ (if q.Coprime s then A (q*k) else ∅)
      rw [ite_eq_left hcp]
      exact mem_filter.mpr ⟨haI,b,hb,hd⟩
    · apply mem_union_left
      apply mem_union_right
      change a ∈ (if p.Coprime s then B 0 else ∅)
      rw [ite_eq_left hcp]
      exact mem_filter.mpr ⟨haI,b,hb,by simpa only [add_zero] using hd⟩
    · apply mem_union_right
      change a ∈ (if p.Coprime s then B (-(p*k)) else ∅)
      rw [ite_eq_left hcp]
      exact mem_filter.mpr ⟨haI,b,hb,by simpa only [sub_eq_add_neg] using hd⟩
  have hcard : ((I.filter (badLine N k p q s)).card:ℝ) ≤
      (A₀.card:ℝ)+A₁.card+B₀.card+B₁.card := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  let X := (T:ℝ)/((q:ℝ)*s)+1
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hA' (c : ℤ) : ((if q.Coprime s then A c else ∅).card:ℝ) ≤ X := by
    split_ifs with he
    · exact hA c he
    · simpa using hX
  have hB' (c : ℤ) : ((if p.Coprime s then B c else ∅).card:ℝ) ≤ X := by
    split_ifs with he
    · exact hB c he
    · simpa using hX
  change (((I.filter (badLine N k p q s)).card:ℕ):ℝ) ≤ 4*X
  have hsum := add_le_add (add_le_add (add_le_add (hA' 0) (hA' (q*k))) (hB' 0)) (hB' (-(p*k)))
  exact hcard.trans (hsum.trans_eq (by ring))

def covered (N k l : ℤ) (p q G T : ℕ) : Finset ℤ :=
  (candidates N k p q G).biUnion (fun s => (Ico l (l+(T:ℤ))).filter (badLine N k p q s))

set_option maxHeartbeats 600000 in
theorem covered_card (N k l : ℤ) (p q G T : ℕ) (hq : 0 < q) (hG : 0 < G)
    (hpq : p.Coprime q) :
    ((covered N k l p q G T).card:ℝ) ≤
      ((candidates N k p q G).card:ℝ)* (4*((T:ℝ)/((q:ℝ)*G)+1)) := by
  have hU : ((covered N k l p q G T).card:ℝ) ≤
      ∑ s ∈ candidates N k p q G, (((Ico l (l+(T:ℤ))).filter (badLine N k p q s)).card:ℝ) := by
    exact_mod_cast (show (covered N k l p q G T).card ≤ _ from card_biUnion_le)
  refine hU.trans ?_
  calc
    _ ≤ ∑ _s ∈ candidates N k p q G, (4*((T:ℝ)/((q:ℝ)*G)+1)) := by
      apply sum_le_sum
      intro s hs
      have hs' := (mem_filter.mp hs).2
      apply (badLine_card N k l p q s T hq (hG.trans_le hs') hpq).trans
      have hsR : (G:ℝ) ≤ s := by exact_mod_cast hs'
      have hqR : (0:ℝ) < q := by exact_mod_cast hq
      have hGR : (0:ℝ) < G := by exact_mod_cast hG
      exact mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_left (show (0:ℝ) ≤ T by positivity) (mul_pos hqR hGR)
          (mul_le_mul_of_nonneg_left hsR hqR.le)) le_rfl) (by norm_num)
    _ = _ := by simp

end
end B33LargeTagCount

end

section

namespace B33WindowZero
open Finset Filter B33Kernel B33RHKernelMain
open scoped Topology
noncomputable section

def kernel (u : ℕ) (keep : ℕ → ℕ → ℕ → Prop) : ℝ := by
  classical
  exact ∑ e ∈ Icc 1 u, ∑ f ∈ Icc 1 u, ∑ g ∈ Icc 1 u,
    if keep e f g then (muWeight e * muWeight f * muWeight g) * cofactorMean (e*f*g) u else 0

theorem mass_bound (u : ℕ) (keep : ℕ → ℕ → ℕ → Prop) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ e ∈ Icc 1 u, ∀ f ∈ Icc 1 u, ∀ g ∈ Icc 1 u,
      |cofactorMean (e*f*g) u| ≤ η) :
    |kernel u keep| ≤ η * (∑ d ∈ Icc 1 u,1/(d:ℝ))^3 := by
  classical
  unfold kernel
  have hmu (e : ℕ) : |muWeight e| ≤ 1/(e:ℝ) := by
    unfold muWeight
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg e : (0:ℝ) ≤ e)]
    exact div_le_div_of_nonneg_right (moebius_abs_le _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ e ∈ Icc 1 u, ∑ f ∈ Icc 1 u, ∑ g ∈ Icc 1 u,
        η * (1/(e:ℝ)) * (1/(f:ℝ)) * (1/(g:ℝ)) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro e he
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro f hf
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro g hg
      split_ifs
      · rw [abs_mul,abs_mul,abs_mul]
        have hm := mul_le_mul (mul_le_mul (hmu e) (hmu f) (abs_nonneg _) (by positivity))
          (hmu g) (abs_nonneg _) (by positivity)
        exact (mul_le_mul hm (h e he f hf g hg) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [abs_zero]; positivity
    _ = _ := by
      let H := ∑ d ∈ Icc 1 u,1/(d:ℝ)
      simp_rw [← mul_sum]
      change (∑ e ∈ Icc 1 u,∑ f ∈ Icc 1 u, η*(1/(e:ℝ))*(1/(f:ℝ))*H) = _
      calc
        _ = ∑ e ∈ Icc 1 u, η*(1/(e:ℝ))*H*H := by
          apply sum_congr rfl
          intro e he
          rw [← sum_mul,← mul_sum]
        _ = _ := by rw [← sum_mul,← sum_mul,← mul_sum]; change η*H*H*H = η*H^3; ring

theorem uniform_cofactor (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ e ∈ Icc 1 (U n), ∀ f ∈ Icc 1 (U n), ∀ g ∈ Icc 1 (U n),
      |cofactorMean (e*f*g) (U n)| ≤ 1/(L n)^A := by
  obtain ⟨N₀,hN₀⟩ := B33Input.T33.mob_small hRH A
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have haux : ∀ᶠ x : ℝ in atTop, 2 ≤ x^(9/400:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/400)).eventually_ge_atTop 2
  filter_upwards [cast.eventually haux,eventually_ge_atTop (max N₀ 1)] with n hx hn
  intro e he f hf g hg
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n from (le_max_right _ _).trans hn)
  have hn₀ : (0:ℝ) < n := by linarith
  have hr (a b : ℝ) (hab : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hn' hab
  have hu : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hb (z : ℕ) (hz : z ∈ Icc 1 (U n)) : (z:ℝ) ≤ (n:ℝ)^(1/16:ℝ) :=
    (by exact_mod_cast (mem_Icc.mp hz).2 : (z:ℝ) ≤ U n).trans hu
  have hprod : ((e*f*g:ℕ):ℝ) ≤ ((n^4:ℕ):ℝ)^(1/20:ℝ) := by
    push_cast
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
    have hh := mul_le_mul (mul_le_mul (hb e he) (hb f hf) (Nat.cast_nonneg _) (by positivity))
      (hb g hg) (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add hn₀,← Real.rpow_add hn₀] at hh
    exact hh.trans (hr _ _ (by norm_num))
  have hrp : (n:ℝ)^(1/25:ℝ)*(n:ℝ)^(9/400:ℝ)=(n:ℝ)^(1/16:ℝ) := by
    rw [← Real.rpow_add hn₀]; norm_num
  have hfloor : ((n^4:ℕ):ℝ)^(1/100:ℝ) ≤ (U n:ℝ) := by
    push_cast
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
    norm_num
    have xp : 1 ≤ (n:ℝ)^(1/25:ℝ) := Real.one_le_rpow hn' (by norm_num)
    have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ (n:ℝ)^(1/25:ℝ) by positivity)
    rw [hrp] at h
    apply le_trans (show (n:ℝ)^(1/25:ℝ) ≤ (n:ℝ)^(1/16:ℝ)/2 by linarith only [h])
    exact B33ScaleFacts.floor_ge_half (by linarith only [h,xp])
  have hpow : n ≤ n^4 := le_self_pow₀ (by exact_mod_cast hn') (by decide)
  have hun : U n ≤ n := by
    apply Nat.floor_le_of_le
    simpa using hr (1/16) 1 (by norm_num)
  have hq : 1 ≤ e*f*g := Nat.mul_pos (Nat.mul_pos (mem_Icc.mp he).1 (mem_Icc.mp hf).1) (mem_Icc.mp hg).1
  have hh := hN₀ (n^4) ((le_max_left _ _).trans (hn.trans hpow)) (e*f*g) hq hprod (U n) hfloor (hun.trans hpow)
  have hl : L n ≤ 1+Real.log ((n^4:ℕ):ℝ) := by
    unfold L
    refine add_le_add le_rfl ?_
    exact Real.log_le_log hn₀ (by exact_mod_cast hpow)
  have hl₀ : 0 < L n := by unfold L; linarith [Real.log_nonneg hn']
  exact hh.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hl₀.le hl A))

theorem all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ keep : ℕ → ℕ → ℕ → Prop,
      |kernel (U n) keep| ≤ 1/(L n)^A := by
  filter_upwards [uniform_cofactor hRH (A+3),eventually_ge_atTop 1] with n hh hn
  intro keep
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < L n := by unfold L; linarith [Real.log_nonneg hn']
  have hun : U n ≤ n := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hn' (by norm_num))
  have h := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hun : Icc 1 (U n) ⊆ Icc 1 n)
    (f:=fun d : ℕ => 1/(d:ℝ)) (fun _ _ _ => by positivity)
  have hl' : ∑ d ∈ Icc 1 (U n),1/(d:ℝ) ≤ L n := by
    apply h.trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div,L] using
      harmonic_le_one_add_log n
  have be := mass_bound (U n) keep (1/(L n)^(A+3)) (by positivity) hh
  apply be.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hl' 3)
    (by positivity : 0 ≤ 1/(L n)^(A+3))).trans_eq
  rw [pow_add]
  field_simp

end
end B33WindowZero

end

section

namespace B33SharedZero

open Finset Filter ArithmeticFunction B33Kernel B33RHKernelMain
open scoped ArithmeticFunction.zeta
noncomputable section

theorem gcd_fiber {R r : ℕ} (hR : 0 < R) (hr : r ∣ R) (U : ℕ) :
    (∑ d ∈ (Icc 1 U).filter (fun d => d.gcd R = r),
      (moebius d : ℝ)/(d.lcm R : ℝ)) =
      ((moebius r : ℝ)/(R : ℝ))*cofactorMean R (U/r) := by
  classical
  have hr0 := Nat.pos_of_dvd_of_pos hr hR
  let fiber := (Icc 1 U).filter (fun d => d.gcd R = r)
  let reduced := fiber.filter (fun d => (d/r).Coprime R)
  let coprimeBox := (Icc 1 (U/r)).filter (fun t => t.Coprime R)
  let weight := fun d : ℕ => (moebius d : ℝ)/(d.lcm R : ℝ)
  change (∑ d ∈ fiber, weight d) = _
  have hsub : (∑ d ∈ reduced, weight d) = ∑ d ∈ fiber, weight d := by
    apply sum_subset (filter_subset _ _)
    intro d hd hf
    have heq := (mem_filter.mp hd).2
    have hn : ¬ Squarefree d := by
      intro hs
      apply hf
      apply mem_filter.mpr
      exact ⟨hd,heq ▸ Nat.coprime_div_gcd_of_squarefree hs⟩
    simp [weight,moebius_eq_zero_of_not_squarefree hn]
  rw [← hsub, cofactorMean,mul_sum]
  apply sum_nbij' (fun d => d/r) (fun t => r*t)
  · intro d hd
    have hd' : d ∈ fiber ∧ (d/r).Coprime R := mem_filter.mp hd
    have hU := (mem_filter.mp hd'.1).1
    have hg := (mem_filter.mp hd'.1).2
    have hc := hd'.2
    have hdiv : r ∣ d := hg ▸ Nat.gcd_dvd_left d R
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,hc⟩
    · exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hU).1 hdiv) hr0
    · exact Nat.div_le_div_right (mem_Icc.mp hU).2
  · intro t ht
    obtain ⟨hU,hcop⟩ := mem_filter.mp ht
    have hgcd : (r*t).gcd R = r := by
      rw [mul_comm]
      exact Nat.gcd_mul_of_coprime_of_dvd hcop hr
    have htU := (Nat.le_div_iff_mul_le hr0).mp (mem_Icc.mp hU).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,hgcd⟩,?_⟩
    · exact Nat.mul_pos hr0 (mem_Icc.mp hU).1
    · simpa only [mul_comm] using htU
    · simpa only [Nat.mul_div_cancel_left _ hr0] using hcop
  · intro d hd
    exact Nat.mul_div_cancel' ((mem_filter.mp (mem_filter.mp hd).1).2 ▸ Nat.gcd_dvd_left d R)
  · intro t _
    exact Nat.mul_div_cancel_left t hr0
  · intro d hd
    have hd' : d ∈ fiber ∧ (d/r).Coprime R := mem_filter.mp hd
    have hg := (mem_filter.mp hd'.1).2
    have hc := hd'.2
    have hcop : r.Coprime (d/r) := (hc.coprime_dvd_right hr).symm
    have hmul : r*(d/r) = d := Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_left d R)
    have hdenom : d.lcm R = R*(d/r) := by
      apply Nat.eq_of_mul_eq_mul_left hr0
      calc
        r * (d.lcm R) = d*R := by rw [← hg,Nat.gcd_mul_lcm]
        _ = (r*(d/r))*R := congrArg (· * R) hmul.symm
        _ = _ := by ring
    have hmu : moebius d = moebius r*moebius (d/r) := by
      rw [← IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius hcop, hmul]
    change (moebius d : ℝ)/(d.lcm R : ℝ) =
      ((moebius r : ℝ)/(R : ℝ))*muWeight (d/r)
    rw [muWeight,hdenom,hmu,Nat.cast_mul,Int.cast_mul,div_mul_div_comm]

theorem cofactor_sum {R : ℕ} (hR : 0 < R) (U : ℕ) (g : ℕ → ℝ) :
    (∑ d ∈ Icc 1 U, g (d.gcd R)*((moebius d : ℝ)/(d.lcm R : ℝ))) =
      ∑ r ∈ R.divisors, g r*(((moebius r : ℝ)/(R : ℝ))*cofactorMean R (U/r)) := by
  classical
  have hg (d : ℕ) (_ : d ∈ Icc 1 U) : d.gcd R ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hR.ne'⟩
  rw [← sum_fiberwise_of_maps_to hg]
  apply sum_congr rfl
  intro r hr
  rw [← gcd_fiber hR (Nat.dvd_of_mem_divisors hr),mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [(mem_filter.mp hd).2]

private def reweight (f : ArithmeticFunction ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (f n : ℝ) / (n : ℝ), by simp⟩

private theorem reweight_mul (f g : ArithmeticFunction ℕ) :
    reweight (f*g) = reweight f*reweight g := by
  ext n
  change ((f*g) n : ℝ) / (n : ℝ) = _
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro ab hab
  change (f ab.1 * g ab.2 : ℕ) / (n : ℝ) =
    ((f ab.1 : ℝ)/(ab.1 : ℝ))*((g ab.2 : ℝ)/(ab.2 : ℝ))
  rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

private theorem harmonic_zeta (T k : ℕ) :
    (∑ n ∈ Ioc 0 T, reweight (ζ^(k+1)) n) ≤
      (harmonic T : ℝ)^(k+1) := by
  induction k generalizing T with
  | zero =>
    rw [zero_add,pow_one,pow_one,B33DivisorMoment.real_harmonic_eq_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro n hn
    simp [reweight,(mem_Ioc.mp hn).1.ne',one_div]
  | succ k ih =>
    rw [show ζ^(k+1+1) = ζ*ζ^(k+1) from pow_succ' _ _,reweight_mul,
      sum_Ioc_mul_eq_sum_sum]
    calc
      _ ≤ ∑ n ∈ Ioc 0 T, (n : ℝ)⁻¹ * (harmonic T : ℝ)^(k+1) := by
        apply sum_le_sum
        intro n hn
        have he : reweight ζ n = (n : ℝ)⁻¹ := by
          simp [reweight,(mem_Ioc.mp hn).1.ne',one_div]
        rw [he]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (ih (T/n)).trans (pow_le_pow_left₀ (B33DivisorMoment.real_harmonic_nonneg _)
          (B33DivisorMoment.real_harmonic_mono (Nat.div_le_self _ _)) _)
      _ = _ := by
        rw [← sum_mul,← B33DivisorMoment.real_harmonic_eq_sum]
        exact (pow_succ' _ (k+1)).symm

theorem harmonic_divisor_fourth (T : ℕ) :
    (∑ n ∈ Ioc 0 T, (n.divisors.card : ℝ)^4/n) ≤ (harmonic T : ℝ)^16 := by
  apply le_trans _ (harmonic_zeta T 15)
  apply sum_le_sum
  intro n hn
  have h := B33DivisorMoment.card_divisors_fourth_le_zeta_sixteen n
  have h' : (n.divisors.card : ℝ)^4 ≤ ((ζ^16) n : ℝ) := by
    exact_mod_cast h
  exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg n)

private theorem uniform_cofactor (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ R ∈ Ioc 0 ((U n)^3), ∀ r : ℕ,
      0 < r → (r : ℝ) ≤ (n : ℝ)^(1/64:ℝ) →
        |cofactorMean R (U n/r)| ≤ 1/(L n)^A := by
  obtain ⟨N₀,hN₀⟩ := B33Input.T33.mob_small hRH A
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ev : ∀ᶠ x : ℝ in atTop, 4 ≤ x^(11/1600:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<11/1600)).eventually_ge_atTop 4
  filter_upwards [cast.eventually ev,eventually_ge_atTop (max N₀ 1)] with n hnscale hn
  intro R hR r hr hrsize
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from (le_max_right _ _).trans hn)
  have hn0 : (0:ℝ) < n := by linarith
  have hpow (a b : ℝ) (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b :=
    Real.rpow_le_rpow_of_exponent_le hn1 h
  have hNpow : n ≤ n^4 := le_self_pow₀ (by exact_mod_cast hn1) (by decide)
  have hR0 : 0 < R := (mem_Ioc.mp hR).1
  have hU : (U n : ℝ) ≤ (n : ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hlarge : 2 ≤ (n : ℝ)^(1/16:ℝ) :=
    le_trans (by norm_num : (2:ℝ) ≤ 4) (hnscale.trans (hpow _ _ (by norm_num)))
  have hUl : (n:ℝ)^(1/16:ℝ)/2 ≤ (U n : ℝ) :=
    B33ScaleFacts.floor_ge_half hlarge
  have hQ : (R:ℝ) ≤ ((n^4:ℕ):ℝ)^(1/20:ℝ) := by
    push_cast
    rw [← Real.rpow_natCast_mul hn0.le]
    have hR' : (R:ℝ) ≤ (U n:ℝ)^3 := by exact_mod_cast (mem_Ioc.mp hR).2
    apply hR'.trans
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hU 3).trans
    rw [← Real.rpow_mul_natCast hn0.le]
    exact hpow _ _ (by norm_num)
  have hmin : ((n^4:ℕ):ℝ)^(1/100:ℝ) ≤ (U n/r : ℕ) := by
    push_cast
    rw [← Real.rpow_natCast_mul hn0.le]
    norm_num
    have ht : (n:ℝ)^(1/25:ℝ) * (n:ℝ)^(1/64:ℝ) * (n:ℝ)^(11/1600:ℝ) =
        (n:ℝ)^(1/16:ℝ) := by
      rw [← Real.rpow_add hn0,← Real.rpow_add hn0]
      norm_num
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have hX : 1 ≤ (n:ℝ)^(1/25:ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have h2 : (2*(n:ℝ)^(1/25:ℝ)) * r ≤ (U n : ℝ) := by
      apply le_trans (mul_le_mul_of_nonneg_left hrsize (by positivity))
      have ht' := mul_le_mul_of_nonneg_left hnscale
        (show 0 ≤ (n:ℝ)^(1/25:ℝ) * (n:ℝ)^(1/64:ℝ) by positivity)
      rw [ht] at ht'
      nlinarith only [hUl,ht']
    have hdiv : (U n:ℝ)/r < (U n/r:ℕ)+1 := by
      apply (div_lt_iff₀ hr').mpr
      have hlt := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (U n/r))
      exact_mod_cast hlt
    linarith only [(le_div_iff₀ hr').mpr h2,hdiv,hX]
  have hUle : U n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hn1 (by norm_num))
  have hmax : U n/r ≤ n^4 := (Nat.div_le_self _ _).trans (hUle.trans hNpow)
  have hh := hN₀ (n^4) ((le_max_left _ _).trans (hn.trans hNpow)) R hR0 hQ _ hmin hmax
  have hL : L n ≤ 1+Real.log ((n^4:ℕ):ℝ) := by
    unfold L
    exact add_le_add_right (Real.log_le_log hn0 (by exact_mod_cast hNpow)) 1
  have hL0 : 0 < L n := by unfold L; linarith [Real.log_nonneg hn1]
  exact hh.trans (one_div_le_one_div_of_le (pow_pos hL0 A) (pow_le_pow_left₀ hL0.le hL A))

def kernel (X U cap : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ R ∈ Ioc 0 X,
    ∑ z ∈ (R.divisors.product (R.divisors.product (R.divisors.product R.divisors))),
      if z.2.2.2 ≤ cap then
        w R z.1 z.2.1 z.2.2.1 z.2.2.2 *
          (((moebius z.2.2.2 : ℝ)/(R:ℝ))*cofactorMean R (U/z.2.2.2))
      else 0

theorem kernel_bound (X U cap : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ R e f g r, |w R e f g r| ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (hc : ∀ R ∈ Ioc 0 X, ∀ r ∈ R.divisors, r ≤ cap → |cofactorMean R (U/r)| ≤ η) :
    |kernel X U cap w| ≤ η*(harmonic X:ℝ)^16 := by
  classical
  unfold kernel
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ R ∈ Ioc 0 X, η*((R.divisors.card:ℝ)^4/R) := by
      apply sum_le_sum
      intro R hR
      apply (abs_sum_le_sum_abs _ _).trans
      let D := R.divisors.product (R.divisors.product (R.divisors.product R.divisors))
      have hR' : 0 < (R:ℝ) := by exact_mod_cast (mem_Ioc.mp hR).1
      calc
        _ ≤ ∑ z ∈ D, η/(R:ℝ) := by
          apply sum_le_sum
          intro z hz
          split_ifs with ht
          · have hd : z.2.2.2 ∈ R.divisors :=
              (mem_product.mp (mem_product.mp (mem_product.mp hz).2).2).2
            rw [abs_mul,abs_mul,abs_div,abs_of_pos hR']
            have hm : |(moebius z.2.2.2:ℝ)|/(R:ℝ) ≤ 1/R :=
              div_le_div_of_nonneg_right (B33Kernel.moebius_abs_le _) hR'.le
            have hu := mul_le_mul hm (hc R hR _ hd ht) (abs_nonneg _) (by positivity)
            exact (mul_le_mul (hw _ _ _ _ _) hu (by positivity) zero_le_one).trans_eq (by ring)
          · simp [div_nonneg hη hR'.le]
        _ = _ := by
          have hcard : D.card = R.divisors.card^4 := by
            let E := R.divisors
            have h₂ : (E.product E).card = E.card * E.card := card_product E E
            have h₃ : (E.product (E.product E)).card = E.card * (E.product E).card := card_product E _
            have h₄ : D.card = E.card * (E.product (E.product E)).card := card_product E _
            change D.card = E.card^4
            rw [h₄,h₃,h₂]
            ring
          simp only [sum_const,nsmul_eq_mul,hcard,Nat.cast_pow]
          ring
    _ = η*(∑ R ∈ Ioc 0 X, (R.divisors.card:ℝ)^4/R) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_divisor_fourth X) hη

theorem all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ cap : ℕ, (cap:ℝ) ≤ (n:ℝ)^(1/64:ℝ) →
      ∀ w : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ, (∀ R e f g r, |w R e f g r| ≤ 1) →
        |kernel ((U n)^3) (U n) cap w| ≤ 3^16/(L n)^A := by
  filter_upwards [uniform_cofactor hRH (A+16),eventually_ge_atTop 1] with n h hn
  intro cap hcap w hw
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hL0 : 0 < L n := by unfold L; linarith [Real.log_nonneg hn1]
  have hUle : U n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hn1 (by norm_num))
  have hb : (harmonic ((U n)^3):ℝ) ≤ 3*L n := by
    apply (B33DivisorMoment.real_harmonic_mono (Nat.pow_le_pow_left hUle 3)).trans
    apply (harmonic_le_one_add_log (n^3)).trans
    push_cast
    rw [Real.log_pow]
    unfold L
    norm_num
    linarith
  apply (kernel_bound _ _ _ w hw (1/(L n)^(A+16)) (by positivity) ?_).trans
  · apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (B33DivisorMoment.real_harmonic_nonneg _) hb 16) (by positivity)).trans_eq
    rw [mul_pow,pow_add]
    field_simp [hL0.ne']
  · intro R hR r hr hrcap
    have hr' : (r:ℝ) ≤ cap := by exact_mod_cast hrcap
    exact h R hR r (Nat.pos_of_mem_divisors hr) (hr'.trans hcap)

end
end B33SharedZero

end
