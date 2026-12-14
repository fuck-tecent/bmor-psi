import Conjectures.Goldbach.FctCube10.ZeroGlobal
import Conjectures.Goldbach.FctCube10.CleanDirectRaw
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Conjectures.Goldbach.FctCube10.Rational
import Mathlib.NumberTheory.Padics.RingHoms
section
-- C10ZeroSmallRoot
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
open Disk
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
def Deep (n:ℤ) (x:L) : Prop := x=0 ∨ n≤v x
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
theorem deep_plus {a b:L} {n:ℤ} (ha:Deep n a) (hb:Deep n b) : Deep n (a+b) := by
  by_cases h:a+b=0
  · exact Or.inl h
  by_cases h₁:a=0
  · simpa [h₁] using hb
  by_cases h₂:b=0
  · simpa [h₂] using ha
  exact Or.inr ((le_min (ha.resolve_left h₁) (hb.resolve_left h₂)).trans (v_add_ge h₁ h₂ h))
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
theorem deep_mul {a b:L} {m n:ℤ} (ha:Deep m a) (hb:Deep n b) : Deep (m+n) (a*b) := by
  rcases ha with rfl|ha
  · exact Or.inl (zero_mul _)
  rcases hb with rfl|hb
  · exact Or.inl (mul_zero _)
  by_cases h:a*b=0
  · exact Or.inl h
  rw [Deep,v_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact Or.inr (add_le_add ha hb)
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
theorem deep_rat {r:ℚ} (hr:‖(r:Q)‖≤1) : Deep 0 (r:L) := by
  by_cases h:r=0
  · exact Or.inl (by rw [h,Rat.cast_zero])
  exact Or.inr ((v_rat_iff h 0).mpr (by simpa using hr))
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
theorem small_root {q l z:L} (hq:q≠0) (hv:0≤v q) (hl:v l=2) (hl0:l≠0)
    (hz:z^2=1-4*q*l^2) :
    ∃ S:L, v S=4 ∧ S=l^2+q*S^2 ∧ (1-2*q*S)^2=1-4*q*l^2 ∧
      Deep 14 (S^2-l^4) := by
  have hp : (1-z)*(1+z)=4*q*l^2 := by linear_combination -hz
  have h4 : v 4=10 := by rw [show (4:L)=2^2 by norm_num,v_pow,v_two];norm_num
  have hp0 : (1-z)*(1+z)≠0 := by rw [hp];exact mul_ne_zero (mul_ne_zero (by norm_num) hq) (pow_ne_zero _ hl0)
  have ha := left_ne_zero_of_mul hp0
  have hb := right_ne_zero_of_mul hp0
  have hsum : v (1-z)+v (1+z)=14+v q := by
    rw [←v_mul ha hb,hp,v_mul (mul_ne_zero (by norm_num) hq) (pow_ne_zero _ hl0),
      v_mul (by norm_num) hq,h4,v_pow,hl];ring
  have h2 : v ((1-z)+(1+z))=5 := by rw [show (1-z)+(1+z)=2 by ring,v_two]
  have hge := v_add_ge ha hb (by rw [show (1-z)+(1+z)=2 by ring];norm_num)
  have hi : v (1-z)=5 ∨ v (1+z)=5 := by
    rcases lt_trichotomy (v (1-z)) (v (1+z)) with h|h|h
    · exact Or.inl ((v_add_eq ha hb h).symm.trans h2)
    · omega
    · exact Or.inr ((v_add_eq hb ha h).symm.trans (by rw [add_comm];exact h2))
  obtain ⟨a,han,hav,hae⟩ : ∃ a:L, a≠0 ∧ v a=9+v q ∧ a*(2-a)=4*q*l^2 := by
    rcases hi with h|h
    · exact ⟨1+z,hb,by omega,by rw [←hp];ring⟩
    · exact ⟨1-z,ha,by omega,by rw [←hp];ring⟩
  let S := a/(2*q)
  have hs : v S=4 := by
    rw [show S=a/(2*q) from rfl,v_div han (mul_ne_zero (by norm_num) hq),hav,
      v_mul (by norm_num) hq,v_two];omega
  have he : S=l^2+q*S^2 := by
    unfold S
    field_simp
    linear_combination hae
  have hh : (1-2*q*S)^2=1-4*q*l^2 := by linear_combination -4*q*he
  have h0 : S≠0 := by intro h;rw [h,v_zero] at hs;contradiction
  have hs8 : Deep 8 (q*S^2) := Or.inr (by rw [v_mul hq (pow_ne_zero _ h0),v_pow,hs];norm_num;omega)
  have hl8 : Deep 8 (2*l^2) := Or.inr (by rw [v_mul (by norm_num) (pow_ne_zero _ hl0),v_pow,hl,v_two];norm_num)
  have hm := deep_mul hs8 (deep_plus hl8 hs8)
  have eq : S^2-l^4=(q*S^2)*(2*l^2+q*S^2) := by linear_combination (S+l^2+q*S^2)*he
  refine ⟨S,hs,he,hh,?_⟩
  rw [eq]
  exact hm.imp_right (by omega)
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
theorem small_root_rat {α q:ℚ} (ha:‖(α:Q)‖≤1) (hq:q≠0) (hq':‖(q:Q)‖≤1)
    (hz:IsSquare ((θ-(α:L))^2-4*q)) :
    ∃ S:L, S=(lam α)^2+q*S^2 ∧ (1-2*q*S)^2=1-4*q*(lam α)^2 ∧
      Deep 14 (S^2-(lam α)^4) := by
  obtain ⟨z,hz⟩ := hz
  let T := θ-(α:L)
  have hT : T≠0 := (v_diff ha).2
  have hq0 : (q:L)≠0 := by exact_mod_cast hq
  have hz' : (z*lam α)^2=1-4*(q:L)*(lam α)^2 := by
    change (z*T⁻¹)^2=1-4*(q:L)*(T⁻¹)^2
    change T^2-4*(q:L)=z*z at hz
    field_simp
    linear_combination -hz
  obtain ⟨S,_,hs,hz'',hr⟩ := small_root hq0 ((deep_rat hq').resolve_left hq0) (v_lam ha)
    (lam_ne ha) hz'
  exact ⟨S,hs,hz'',hr⟩
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroValuationTable
open IsUltrametricDist Polynomial
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private def High (x:L) := x=0 ∨ 14≤v x
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private def Weight (x:L) (P:ℤ→Prop) := x≠0 → P (v x % 5)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem weight_add {x y:L} {P Q:ℤ→Prop} (a:Weight x P) (b:Weight y Q)
    (d:∀i, P i → Q i → False) :
    Weight (x+y) (fun z => P z ∨ Q z) ∧ (High (x+y) → High x ∧ High y) := by
  by_cases hx:x=0
  · subst x; rw [zero_add]
    exact ⟨fun h => Or.inr (b h),fun h => ⟨Or.inl rfl,h⟩⟩
  by_cases hy:y=0
  · subst y; rw [add_zero]
    exact ⟨fun h => Or.inl (a h),fun h => ⟨h,Or.inl rfl⟩⟩
  have h : v x≠v y := fun he => d _ (a hx) (by rw [he];exact b hy)
  rcases lt_or_gt_of_ne h with lt|gt
  · have he := v_add_eq hx hy lt
    refine ⟨fun _ => Or.inl (by rw [he];exact a hx),fun h => ?_⟩
    have ht := h.resolve_left (v_add_ne hx hy lt)
    rw [he] at ht
    exact ⟨Or.inr ht,Or.inr (ht.trans lt.le)⟩
  · rw [add_comm]
    have he := v_add_eq hy hx gt
    refine ⟨fun _ => Or.inr (by rw [he];exact b hy),fun h => ?_⟩
    have ht := h.resolve_left (v_add_ne hy hx gt)
    rw [he] at ht
    exact ⟨Or.inr (ht.trans gt.le),Or.inr ht⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem term {α:ℚ} (ha:‖(α:ℚ_[2])‖≤1) (q:ℚ) (i:ℕ) (hi:i≤4) :
    Weight ((q:L)*lam α^i) (fun t => t = (2*(i:ℤ)) % 5) ∧
    (High ((q:L)*lam α^i) → ‖(q:ℚ_[2])‖≤1/4) := by
  by_cases hz:q=0
  · subst q; simp [Weight]
  have hq : (q:L)≠0 := by exact_mod_cast hz
  have hp := pow_ne_zero i (lam_ne ha)
  have he : v ((q:L)*lam α^i)=5*padicValRat 2 q+i*2 := by
    rw [v_mul hq hp,v_rat hz,v_pow,v_lam ha]
  constructor
  · intro _
    rw [he]
    omega
  · intro h
    have hv := h.resolve_left (mul_ne_zero hq hp)
    rw [he] at hv
    have hh := (v_rat_iff hz 2).mp (by rw [v_rat hz]; omega)
    norm_num at hh ⊢
    exact hh
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
theorem table {α:ℚ} (ha:‖(α:ℚ_[2])‖≤1) (z0 z1 z2 z3 z4:ℚ) {y:L}
    (h:y=(z0:L)+z1*lam α+z2*lam α^2+z3*lam α^3+z4*lam α^4)
    (hy:y=0 ∨ 14≤v y) :
    ‖(z0:ℚ_[2])‖≤1/4 ∧ ‖(z1:ℚ_[2])‖≤1/4 ∧ ‖(z2:ℚ_[2])‖≤1/4 ∧
    ‖(z3:ℚ_[2])‖≤1/4 ∧ ‖(z4:ℚ_[2])‖≤1/4 := by
  obtain ⟨a,ha'⟩ := term ha z0 0 (by decide)
  obtain ⟨b,hb'⟩ := term ha z1 1 (by decide)
  obtain ⟨c,hc'⟩ := term ha z2 2 (by decide)
  obtain ⟨d,hd'⟩ := term ha z3 3 (by decide)
  obtain ⟨e,he'⟩ := term ha z4 4 (by decide)
  obtain ⟨m1,s1⟩ := weight_add a b (by norm_num)
  obtain ⟨m2,s2⟩ := weight_add m1 c (by norm_num)
  obtain ⟨m3,s3⟩ := weight_add m2 d (by norm_num; omega)
  obtain ⟨_,s4⟩ := weight_add m3 e (by norm_num; omega)
  rw [h] at hy
  obtain ⟨p4,r4⟩ := s4 (by simp only [pow_zero,mul_one,pow_one]; exact hy)
  obtain ⟨p3,r3⟩ := s3 p4
  obtain ⟨p2,r2⟩ := s2 p3
  obtain ⟨r0,r1⟩ := s1 p2
  exact ⟨ha' r0,hb' r1,hc' r2,hd' r3,he' r4⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private def P5 (α:ℚ) := α^5 -11250*α^3+759375*α^2-18984375*α
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private def D5 (α:ℚ) := 4*P5 α + 664453125
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private def c2 (α:ℚ) := 10*α^2-11250
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private def c3 (α:ℚ) := 10*α^3-33750*α+759375
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private def c4 (α:ℚ) := 5*α^4-33750*α^2+1518750*α-18984375
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem norm_four : ‖(4:ℚ_[2])‖=1/4 := by
  rw [show (4:ℚ_[2])=2^2 by norm_num,norm_pow,show ‖(2:ℚ_[2])‖=1/2 by
    simpa [one_div] using (Padic.norm_p (p:=2))]
  norm_num
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem D5_norm {α:ℚ} (ha:‖(α:ℚ_[2])‖≤1) : ‖(D5 α:ℚ_[2])‖=1 := by
  let t : ℤ_[2] := ⟨(α:ℚ_[2]),ha⟩
  have hp : ‖(P5 α:ℚ_[2])‖ ≤ 1 := by
    have he : (P5 α:ℚ_[2])=↑(t^5 -11250*t^3+759375*t^2-18984375*t:ℤ_[2]) := by
      unfold P5;push_cast;rfl
    rw [he];exact PadicInt.norm_le_one _
  have ho : ‖(664453125:ℚ_[2])‖=1 := by
    simpa using (Padic.norm_natCast_eq_one_iff (p:=2) (n:=664453125)).mpr (by decide)
  have hl : ‖(4:ℚ_[2])*(P5 α:ℚ_[2])‖ < ‖(664453125:ℚ_[2])‖ := by
    rw [norm_mul,norm_four,ho];linarith
  rw [D5,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_ofNat,
    norm_add_eq_max_of_norm_ne_norm hl.ne,max_eq_right hl.le,ho]
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem htheta :
    4*(θ^5-11250*θ^3+759375*θ^2-18984375*θ)+664453125=0 := by
  have h:=root_g
  simp only [g,map_sub,map_add,map_mul,map_pow,map_ofNat,aeval_X] at h
  unfold θ
  linear_combination h/256
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem lam_identity {α:ℚ} (ha:‖(α:ℚ_[2])‖≤1) :
    (D5 α:L)*lam α^5= -4*(1+↑(5*α:ℚ)*lam α+(c2 α:L)*lam α^2+
      (c3 α:L)*lam α^3+(c4 α:L)*lam α^4) := by
  unfold c2 c3 c4 D5 P5 lam
  push_cast
  have h0 := (v_diff ha).2
  field_simp
  linear_combination htheta
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
theorem lam5 {α:ℚ} (ha:‖(α:ℚ_[2])‖≤1) :
    ∃ z0 z1 z2 z3 z4:ℚ,
      lam α^5=(z0:L)+z1*lam α+z2*lam α^2+z3*lam α^3+z4*lam α^4 ∧
      ‖(z0:ℚ_[2])‖≤1/4 ∧ ‖(z1:ℚ_[2])‖≤1/4 ∧ ‖(z2:ℚ_[2])‖≤1/4 ∧
      ‖(z3:ℚ_[2])‖≤1/4 ∧ ‖(z4:ℚ_[2])‖≤1/4 := by
  let t : ℤ_[2] := ⟨(α:ℚ_[2]),ha⟩
  let b := fun z:ℚ => -4*z/D5 α
  have hb {q:ℚ} (e:ℤ_[2]) (he:(q:ℚ_[2])=e) : ‖(b q:ℚ_[2])‖≤1/4 := by
    rw [show b q= -4*q/D5 α by rfl,Rat.cast_div,Rat.cast_mul,Rat.cast_neg,
      Rat.cast_ofNat,norm_div,norm_mul,norm_neg,norm_four,he,D5_norm ha,div_one]
    exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one _)
  refine ⟨b 1,b (5*α),b (c2 α),b (c3 α),b (c4 α),?_,hb 1 (by simp),
    hb (5*t) (by push_cast;rfl),hb (10*t^2-11250) (by unfold c2;push_cast;rfl),
    hb (10*t^3-33750*t+759375) (by unfold c3;push_cast;rfl),
    hb (5*t^4-33750*t^2+1518750*t-18984375) (by unfold c4;push_cast;rfl)⟩
  have hd : D5 α≠0 := by
    intro hz;have h:=D5_norm ha;rw [hz,Rat.cast_zero,norm_zero] at h;norm_num at h
  have hd' : (D5 α:L) ≠ 0 := by exact_mod_cast hd
  have h:=lam_identity ha
  dsimp only [b]
  push_cast at h ⊢
  field_simp
  linear_combination h
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroTiny
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
open Disk
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8000 in
def Tiny (l y:L) : Prop :=
  ∃ a b c d e:ℚ, y=(a:L)+b*l+c*l^2+d*l^3+e*l^4 ∧
    ‖(a:Q)‖≤1/4 ∧ ‖(b:Q)‖≤1/4 ∧ ‖(c:Q)‖≤1/4 ∧ ‖(d:Q)‖≤1/4 ∧ ‖(e:Q)‖≤1/4
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8000 in
theorem tiny_next {l:L} (h:Tiny l (l^5)) : Tiny l (l^6) := by
  obtain ⟨a,b,c,d,e,h,ha,hb,hc,hd,he⟩ := h
  have he1 : ‖(e:Q)‖ ≤ 1 := by linarith
  refine ⟨e*a,a+e*b,b+e*c,c+e*d,d+e*e,?_,?_,?_,?_,?_,?_⟩
  · push_cast
    linear_combination (l+e)*h
  all_goals push_cast
  · exact mul_le he1 ha
  · exact add_le ha (mul_le he1 hb)
  · exact add_le hb (mul_le he1 hc)
  · exact add_le hc (mul_le he1 hd)
  · exact add_le hd (mul_le he1 he)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8000 in
theorem big_scale (b c:ℚ) : ∃ a:ℚ, ‖(a:Q)‖ = M b c ∧ a≠0 ∧
    ‖((1/a:ℚ):Q)‖≤1 ∧ ‖((b/a:ℚ):Q)‖≤1 ∧ ‖((c/a:ℚ):Q)‖≤1 := by
  have he : ∃ a:ℚ, ‖(a:Q)‖=M b c := by
    unfold M
    rcases max_choice 1 (max ‖(b:Q)‖ ‖(c:Q)‖) with h|h
    · exact ⟨1,by rw [h,Rat.cast_one,norm_one]⟩
    · rw [h]
      rcases max_choice ‖(b:Q)‖ ‖(c:Q)‖ with e|e
      · exact ⟨b,e.symm⟩
      · exact ⟨c,e.symm⟩
  obtain ⟨a,h⟩ := he
  have ha : 1≤M b c := le_max_left _ _
  have hn : a≠0 := by intro h';rw [h',Rat.cast_zero,norm_zero] at h;linarith
  refine ⟨a,h,hn,?_,?_,?_⟩
  all_goals rw [Rat.cast_div,norm_div,h,div_le_iff₀ (by linarith : 0<M b c),one_mul]
  · rw [Rat.cast_one,norm_one];exact ha
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8000 in
theorem unscale {a b c z t w:ℚ} (ha: ‖(a:Q)‖=M b c)
    (ht:‖(t:Q)‖≤1/4) (hw:‖(w:Q)‖≤1/4)
    (h: ‖(((z/a-(b/a)*t-(c/a)*w):ℚ):Q)‖≤1/4) : ‖(z:Q)‖≤M b c/4 := by
  have ha' : 1≤M b c := le_max_left _ _
  have hb : ‖(b:Q)/(a:Q)‖≤1 := by
    rw [norm_div,ha,div_le_iff₀ (by linarith : 0<M b c),one_mul]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hc : ‖(c:Q)/(a:Q)‖≤1 := by
    rw [norm_div,ha,div_le_iff₀ (by linarith : 0<M b c),one_mul]
    exact (le_max_right _ _).trans (le_max_right _ _)
  push_cast at h
  have hh := add_le (add_le h (mul_le hc hw)) (mul_le hb ht)
  rw [sub_add_cancel,sub_add_cancel,norm_div,ha,div_le_iff₀ (by linarith : 0<M b c)] at hh
  linarith
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8000 in
theorem deep_param {α b c a:ℚ} (hα:‖(α:Q)‖≤1)
    (hi:‖((1/a:ℚ):Q)‖≤1) (hb:‖((b/a:ℚ):Q)‖≤1) (hc:‖((c/a:ℚ):Q)‖≤1)
    {Z:L} (hZ:Deep 14 Z) :
    Deep 14 (Z*(1+(b:L)*lam α+c*lam α^2)/(a:L)) := by
  have hl : Deep 0 (lam α) := Or.inr (by rw [v_lam hα];decide)
  have hl2 : Deep 0 (lam α^2) := Or.inr (by rw [v_pow,v_lam hα];norm_num)
  have h : Deep 0 (((1/a:ℚ):L)+((b/a:ℚ):L)*lam α+((c/a:ℚ):L)*lam α^2) :=
    deep_plus (deep_plus (deep_rat hi) (deep_mul (deep_rat hb) hl)) (deep_mul (deep_rat hc) hl2)
  push_cast at h
  rw [show Z*(1+(b:L)*lam α+c*lam α^2)/(a:L)=
    Z*(1/(a:L)+(b:L)/a*lam α+(c:L)/a*lam α^2) by ring]
  exact deep_mul hZ h
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8000 in
theorem coeffs {α b c:ℚ} (ha:‖(α:Q)‖≤1)
    (h5:Tiny (lam α) (lam α^5)) {Z:L} (hZ:Deep 14 Z)
    (z0 z1 z2 z3 z4:ℚ)
    (h:(z0:L)+z1*lam α+z2*lam α^2+z3*lam α^3+z4*lam α^4=
        Z*(1+(b:L)*lam α+c*lam α^2)+b*lam α^5+c*lam α^6) :
    ‖(z0:Q)‖≤M b c/4 ∧ ‖(z1:Q)‖≤M b c/4 ∧ ‖(z2:Q)‖≤M b c/4 ∧
    ‖(z3:Q)‖≤M b c/4 ∧ ‖(z4:Q)‖≤M b c/4 := by
  obtain ⟨a,ha',ha0,hi,hb,hc⟩ := big_scale b c
  obtain ⟨w0,w1,w2,w3,w4,hw,hw0,hw1,hw2,hw3,hw4⟩ := tiny_next h5
  obtain ⟨t0,t1,t2,t3,t4,ht,ht0,ht1,ht2,ht3,ht4⟩ := h5
  have hy := deep_param ha hi hb hc hZ
  have htab := table ha (z0/a-(b/a)*t0-(c/a)*w0) (z1/a-(b/a)*t1-(c/a)*w1)
    (z2/a-(b/a)*t2-(c/a)*w2) (z3/a-(b/a)*t3-(c/a)*w3) (z4/a-(b/a)*t4-(c/a)*w4)
    (by
      push_cast
      linear_combination -h/(a:L)-(b:L)/(a:L)*ht-(c:L)/(a:L)*hw) hy
  obtain ⟨h0,h1,h2,h3,h4⟩ := htab
  exact ⟨unscale ha' ht0 hw0 h0,unscale ha' ht1 hw1 h1,unscale ha' ht2 hw2 h2,
    unscale ha' ht3 hw3 h3,unscale ha' ht4 hw4 h4⟩
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroHalf
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
open Disk
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 9000 in
private theorem signed {α q b c d e d' z0 z1 z2 z3 f:ℚ} {S:L}
    (ha:‖(α:Q)‖≤1) (hq:‖(q:Q)‖≤1) (h0:q≠0)
    (hd:‖4*(4*(q:Q))*d^2‖=1) (he:‖2*(d:Q)*e‖≤1)
    (hS:S=(lam α)^2+q*S^2) (hZ:Deep 14 (S^2-(lam α)^4))
    (hz:(z3:L)+z2*lam α+z1*lam α^2+z0*lam α^3=
        (1-2*(q:L)*S)*(1+b*lam α+c*lam α^2))
    (hf:z1+4*q*z3=f*d) (hg:z0+4*q*z2=f*e)
    (hd':z1-b*z2+(b^2-c)*z3= -f*d') :
    ‖(b:Q)/q‖≤1/4 ∧ ‖((b:Q)^2/4-c)/q-1‖≤1/4 ∧ ‖4*((b:Q)^2/4-c)*d'^2‖=1 := by
  let u := (1-z3)/(2*q^2)
  let v' := (b-z2)/(2*q^2)
  let w := (c-2*q-z1)/(2*q^2)
  let r := (-2*q*b-z0)/(2*q^2)
  let s := (-c-q)/q
  have hq0 : (q:L)≠0 := by exact_mod_cast h0
  have hu : z3=1-2*q*(q*u) := by unfold u;field_simp;ring
  have hv : z2=b-2*q*(q*v') := by unfold v';field_simp;ring
  have hw : z1=c-2*q*(1+q*w) := by unfold w;field_simp;ring
  have hr : z0= -2*q*(b+q*r) := by unfold r;field_simp;ring
  have hs : c+q+q*s=0 := by unfold s;field_simp;ring
  have hc := coeffs (b:=b) (c:=c) ha (lam5 ha) hZ u v' w r s (by
    rw [hu,hv,hw,hr] at hz
    have hs' : (c:L)+q+q*s=0 := by exact_mod_cast hs
    push_cast at hz
    apply mul_left_cancel₀ (show 2*(q:L)^2≠0 from mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0))
    linear_combination -hz+2*(q:L)*(1+b*lam α+c*lam α^2)*hS+2*(q:L)*lam α^4*hs')
  obtain ⟨h1,h2,h3,h4,h5⟩ := hc
  rw [hw,hu] at hf
  rw [hr,hv] at hg
  rw [hw,hv,hu] at hd'
  exact matrix (d':=(d':Q)) (f:=(f:Q)) hq (by exact_mod_cast h0) hd he h1 h2 h3 h4 h5
    (by exact_mod_cast hs) (by exact_mod_cast hf) (by exact_mod_cast hg) (by exact_mod_cast hd')
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 9000 in
theorem half_bounds {α q b c d e d' z0 z1 z2 z3 f:ℚ}
    (ha:‖(α:Q)‖≤1) (hq:‖(q:Q)‖≤1) (h0:q≠0)
    (hd:‖4*(4*(q:Q))*d^2‖=1) (he:‖2*(d:Q)*e‖≤1)
    (hs:IsSquare ((θ-(α:L))^2-4*q))
    (ht:let T:=γ/4-(α:L); ((z3:L)*T^3+z2*T^2+z1*T+z0)^2=
        (T^2-((4*q:ℚ):L))*(T^2+b*T+c)^2)
    (hf:z1+4*q*z3=f*d) (hg:z0+4*q*z2=f*e)
    (hd':z1-b*z2+(b^2-c)*z3= -f*d') :
    ‖(b:Q)/q‖≤1/4 ∧ ‖((b:Q)^2/4-c)/q-1‖≤1/4 ∧ ‖4*((b:Q)^2/4-c)*d'^2‖=1 := by
  obtain ⟨S,hS,hsq,hZ⟩ := small_root_rat ha h0 hq hs
  let T := θ-(α:L)
  have hT : T≠0 := (v_diff ha).2
  have hz : ((z3:L)+z2*lam α+z1*lam α^2+z0*lam α^3)^2=
        ((1-2*(q:L)*S)*(1+b*lam α+c*lam α^2))^2 := by
    rw [mul_pow,hsq]
    change ((z3:L)*T^3+z2*T^2+z1*T+z0)^2=(T^2-((4*q:ℚ):L))*(T^2+b*T+c)^2 at ht
    push_cast at ht
    rw [show lam α=T⁻¹ from rfl]
    field_simp
    linear_combination ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h|h
  · exact signed ha hq h0 hd he hS hZ h hf hg hd'
  · exact signed (z0:=-z0) (z1:=-z1) (z2:=-z2) (z3:=-z3) (f:=-f) ha hq h0 hd he hS hZ
      (by push_cast;linear_combination -h) (by linear_combination -hf)
      (by linear_combination -hg) (by linear_combination -hd')
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroAdvance
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
open Disk
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 1300000 in
theorem delta_norm {n:ℕ} {q:Q} (h:‖q/4^n-1‖≤1/4) : q≠0 ∧ ‖q‖≤1 := by
  have hu := point_unit h
  have hv : (4:Q)^n≠0 := pow_ne_zero _ (by norm_num)
  rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hv)] at hu
  refine ⟨norm_ne_zero_iff.mp (hu.symm ▸ norm_ne_zero_iff.mpr hv),?_⟩
  rw [hu,norm_pow,n4]
  exact pow_le_one₀ (by norm_num) (by norm_num)
set_option maxHeartbeats 1300000 in
theorem alpha_norm {α:Q} (h:‖α-1‖≤1/2) : ‖α‖≤1 := by
  have ha := add_le (h.trans (by norm_num : (1:ℝ)/2≤1)) (show ‖(1:Q)‖≤1 by simp)
  simpa using ha
set_option maxHeartbeats 1300000 in
theorem advance {n:ℕ} {α q b c:Q} (ha:‖α-1‖≤1/2) (hq:‖q/4^n-1‖≤1/4)
    (hb:‖b/q‖≤1/4) (hc:‖(b^2/4-c)/q-1‖≤1/4) :
    ‖α-b/2-1‖ ≤1/2 ∧ ‖(b^2/4-c)/4^n-1‖≤1/4 := by
  obtain ⟨h0,hq'⟩ := delta_norm hq
  have hbb := mul_le hq' hb
  rw [mul_div_cancel₀ _ h0] at hbb
  constructor
  · rw [sub_right_comm]
    apply sub_le ha
    rw [norm_div,n2];linarith
  · rw [show (b^2/4-c)/4^n-1=q/4^n*((b^2/4-c)/q-1)+(q/4^n-1) by field_simp;ring]
    exact add_le (mul_le (point_unit hq).le hc) hq
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroChRaw
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Ch19
open Polynomial
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
def r₀ {R : Type} [CommRing R] (a b c d : R) :=
  a^3*b-2*a*b^2-180000*a*b-48600000*b+170100000000-c^2+b*d^2
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
def r₁ {R : Type} [CommRing R] (a b c d : R) :=
  a^4-3*a^2*b+b^2-180000*(a^2-b)-48600000*a-4860000000-2*c*d+a*d^2
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem remainder_identity {R : Type} [CommRing R] (a b c d : R) :
    g R-(C c+C d*X)^2 =
    (X^2+C a*X+C b)*(X^3-C a*X^2+(C a^2-C b)*X+(2*C a*C b-C a^3)-C (d^2)-180000*X+180000*C a+48600000) +
      (C (r₀ a b c d)+C (r₁ a b c d)*X) := by
  simp [g,r₀,r₁,map_ofNat]
  ring
end FctCube10.PureCubic.Five.ZeroSeed.Model.Ch19
end
section
-- C10ZeroCharts
open Polynomial
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Ch19
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
abbrev curve (K : Type) [Field K] : K[X] := g K
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
def U (a b : K) : K[X] := X^2 + C a * X + C b
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
def V (c d : K) : K[X] := C c + C d * X
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem monic_U (a b : K) : (U a b).Monic := by
  rw [U,add_assoc]
  exact monic_X_pow_add degree_linear_lt
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem natDegree_U (a b : K) : (U a b).natDegree = 2 := by
  simpa [U] using natDegree_quadratic (b:=a) (c:=b) (one_ne_zero : (1:K) ≠ 0)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem lt_U (a b c d : K) : (V c d).degree < (U a b).degree := by
  apply degree_lt_degree
  rw [natDegree_U,V,add_comm]
  exact Nat.lt_succ_of_le natDegree_linear_le
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem V_injective {c d c' d' : K} (h : V c d = V c' d') : c=c' ∧ d=d' := by
  constructor
  · simpa [V] using congrArg (fun P : K[X] => P.coeff 0) h
  · simpa [V] using congrArg (fun P : K[X] => P.coeff 1) h
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem dvd_U (a b c d : K) :
    U a b ∣ (V c d)^2 - curve K ↔ r₀ a b c d=0 ∧ r₁ a b c d=0 := by
  rw [← dvd_neg,neg_sub,V,curve,remainder_identity a b c d, ← U]
  rw [dvd_add_right (dvd_mul_right (U a b) _)]
  constructor
  · intro h
    have h0 : V (r₀ a b c d) (r₁ a b c d) = 0 := by
      by_contra hne
      exact (lt_U a b _ _).not_ge (degree_le_of_dvd h hne)
    exact V_injective (c':=0) (d':=0) (by simpa [V] using h0)
  · rintro ⟨h0,h1⟩
    simp [h0,h1]
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Ch19
end
section
-- C10ZeroHalfRaw
open Polynomial
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
open Ch19
noncomputable section
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem raw {α δ e d : ℚ} (hδ : δ≠0)
    (hd : U (-8*α) (16*(α^2-δ)) ∣ (Ch19.V (32*(e-d*α)) (8*d))^2-g ℚ)
    (hsquare : IsSquare ((γ/4-(α:L))^2-δ)) :
    ∃ a b c t : ℚ, ∃ W : ℚ[X],
      U a b ∣ (Ch19.V c t)^2-g ℚ ∧ W.natDegree=3 ∧
      W^2-g ℚ=C (W.leadingCoeff^2) * ((U a b)^2 * U (-8*α) (16*(α^2-δ))) ∧
      U (-8*α) (16*(α^2-δ)) ∣ W+Ch19.V (32*(e-d*α)) (8*d) ∧ U a b ∣ W-Ch19.V c t := by
  apply FctCube10.DirectHalf.raw_shift equiv_g equiv_g_root degree_g irr_g hδ hd
  exact hsquare
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem line {W v : ℚ[X]} (hw : W.natDegree=3) (hv : v.natDegree≤1)
    {a b : ℚ} (hd : U a b ∣ W-v) :
    ∃ t : ℚ, W-v=U a b * (C W.leadingCoeff * X + C t) := by
  obtain ⟨q,hq⟩ := hd
  have ht : v.natDegree<W.natDegree := by omega
  have hq0 : q≠0 := by
    intro he
    rw [he,mul_zero,sub_eq_zero] at hq
    exact ht.ne (congrArg natDegree hq.symm)
  have hh := natDegree_sub_eq_left_of_natDegree_lt ht
  rw [hq,natDegree_mul (monic_U _ _).ne_zero hq0,natDegree_U,hw] at hh
  have h1 : q.natDegree=1 := by omega
  have hl := leadingCoeff_sub_of_degree_lt (degree_lt_degree ht)
  rw [hq,leadingCoeff_mul,(monic_U _ _).leadingCoeff,one_mul] at hl
  refine ⟨q.coeff 0,?_⟩
  rw [hq,←hl,leadingCoeff,h1]
  exact congrArg (fun r => U a b * r) (eq_X_add_C_of_natDegree_le_one h1.le)
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroHalfScale
open Polynomial
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
open Ch19
noncomputable section
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 12000 in
abbrev U₀ (α δ : ℚ) := U (-8*α) (16*(α^2-δ))
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 12000 in
abbrev V₀ (α e d : ℚ) := Ch19.V (32*(e-d*α)) (8*d)
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 12000 in
theorem slope {α δ e d b c e' d' k t j f l m : ℚ} {W : ℚ[X]}
    (hk : k≠0) (hf : 2*k*f= -1)
    (hl : 4*k*l=4*k*α+t) (hm : 4*k*m=4*k*α+j)
    (h0 : W+V₀ α e d=U₀ α δ * (C k*X+C t))
    (h1 : W-V₀ (α-b/2) e' d'=U₀ (α-b/2) (b^2/4-c)*(C k*X+C j)) :
    (-δ+f*d)-b*l+(b^2-c)*1= -f*d' := by
  have h (x:ℚ) : (x^2-δ)*(x+l)+f*(e+d*x)=
      (x^2+b*x+c)*(x+m)-f*(e'+d'*(x+b/2)) := by
    have L := congrArg (Polynomial.eval (4*(x+α))) h0
    have R := congrArg (Polynomial.eval (4*(x+α))) h1
    simp only [U₀,V₀,U,Ch19.V,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_pow] at L R
    apply mul_left_cancel₀ (show (64:ℚ)*k≠0 by positivity)
    linear_combination -L+R+32*(e+d*x+e'+d'*(x+b/2))*hf+
      16*(x^2-δ)*hl-16*(x^2+b*x+c)*hm
  have hlm : l=m+b := by linear_combination (h 1+h (-1)-2*h 0)/2
  linear_combination (h 1-h (-1))/2-b*hlm
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 12000 in
theorem root_identity {α δ e d b c k t f l : ℚ} {W : ℚ[X]}
    (hk : k≠0) (hf : 2*k*f= -1) (hl : 4*k*l=4*k*α+t)
    (h0 : W+V₀ α e d=U₀ α δ * (C k*X+C t))
    (hs : W^2-g ℚ=C (k^2) * ((U₀ (α-b/2) (b^2/4-c))^2 * U₀ α δ)) :
    let T:=γ/4-(α:L)
    ((1:L)*T^3+(l:L)*T^2+((-δ+f*d:ℚ):L)*T+((-δ*l+f*e:ℚ):L))^2=
      (T^2-(δ:L))*(T^2+(b:L)*T+(c:L))^2 := by
  intro T
  have hW := congrArg (aeval γ) h0
  have hS := congrArg (aeval γ) hs
  simp only [U₀,V₀,U,Ch19.V,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,root_g,
    eq_ratCast,sub_zero] at hW hS
  push_cast at hW hS ⊢
  have hf' : 2*(k:L)*f= -1 := by exact_mod_cast hf
  have hl' : 4*(k:L)*l=4*(k:L)*α+t := by exact_mod_cast hl
  have hZ : 64*(k:L)*(1*T^3+l*T^2+(-δ+f*d)*T+(-δ*l+f*e)) = aeval γ W := by
    unfold T
    linear_combination -hW+32*(e+d*(γ/4-α))*hf'+16*((γ/4-α)^2-δ)*hl'
  apply mul_left_cancel₀ (pow_ne_zero 2 (show 64*(k:L)≠0 from mul_ne_zero
    (by norm_num) (by exact_mod_cast hk)))
  rw [← mul_pow,hZ,hS]
  unfold T;ring
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroTangent
open Polynomial
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
open Ch19
noncomputable section
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 10000 in
theorem tangent {α δ e d:ℚ} (hδ : δ≠0)
    (hd : U (-8*α) (16*(α^2-δ)) ∣ (Ch19.V (32*(e-d*α)) (8*d))^2 - g ℚ)
    (hsquare : IsSquare ((γ/4-(α:L))^2-δ)) :
    ∃ b c e' d' z0 z1 z2 z3 f:ℚ,
      U (-8*(α-b/2)) (16*((α-b/2)^2-(b^2/4-c))) ∣
        (Ch19.V (32*(e'-d'*(α-b/2))) (8*d'))^2-g ℚ ∧ f≠0 ∧ z3≠0 ∧
      (let T:=γ/4-(α:L); ((z3:L)*T^3+z2*T^2+z1*T+z0)^2=(T^2-δ)*(T^2+b*T+c)^2) ∧
      z1+δ*z3=f*d ∧ z0+δ*z2=f*e ∧ z1-b*z2+(b^2-c)*z3= -f*d' := by
  obtain ⟨a,a₀,r,r₁,W,hh,hw,hs,hU,hV⟩ := raw hδ hd hsquare
  let b := (a+8*α)/4
  let c := a₀/16-α^2+b*α
  let d' := r₁/8
  let e' := r/32+d'*(α-b/2)
  have hub : U₀ (α-b/2) (b^2/4-c) = U a a₀ := by
    unfold U₀ b c
    congr 1 <;> ring
  have hvb : V₀ (α-b/2) e' d'=Ch19.V r r₁ := by
    unfold V₀ e' d';congr 1 <;> ring
  have hv0 (x y:ℚ) : (Ch19.V x y).natDegree≤1 := by
    rw [Ch19.V,add_comm];exact natDegree_linear_le
  obtain ⟨t,ht⟩ := line hw (v:= -V₀ α e d) (by rw [natDegree_neg];apply hv0)
    (a:= -8*α) (b:=16*(α^2-δ)) (by rw [sub_neg_eq_add];exact hU)
  rw [sub_neg_eq_add] at ht
  obtain ⟨j,hj⟩ := line hw (hv0 r r₁) hV
  rw [←hub] at hs hh hj
  rw [←hvb] at hh hj
  let k := W.leadingCoeff
  have hk : k≠0 := leadingCoeff_ne_zero.mpr (fun he => by rw [he,natDegree_zero] at hw;omega)
  let f : ℚ := -1/(2*k)
  let l := (4*k*α+t)/(4*k)
  let m := (4*k*α+j)/(4*k)
  have hf : 2*k*f= -1 := by unfold f;field_simp
  have hl : 4*k*l=4*k*α+t := by unfold l; field_simp
  have hm : 4*k*m=4*k*α+j := by unfold m; field_simp
  refine ⟨b,c,e',d',-δ*l+f*e,-δ+f*d,l,1,f,hh,?_,one_ne_zero,?_,?_,?_,?_⟩
  · unfold f; exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hk)
  · simpa only [Rat.cast_one] using root_identity (e:=e) (d:=d) (δ:=δ) (b:=b) (c:=c)
      hk hf hl ht hs
  · ring
  · ring
  · exact slope (e:=e) (d:=d) (e':=e') (d':=d') (δ:=δ) (b:=b) (c:=c) hk hf hl hm ht hj
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroDisk
open Polynomial
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Disk
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
private theorem mod16 (p q r:ZMod 16) :
    (fifth (p,q,r)).1=0 → (fifth (p,q,r)).2.1=8 →
    2*(fifth (p,q,r)).2.2=0 → 8*p=0 ∧ 8*q=0 ∧ 8*r=8 := by
  intro hp hq hr
  have h16 : (16:ZMod 16)=0 := by decide
  have half : ∀ z:ZMod 16, 8*z=0 → ∃ t:ZMod 16, z=2*t := by decide +kernel
  have reduce (x y z:ZMod 16) : 8*(fifth (x,y,z)).1=8*x := by
    have e : ∀ t:ZMod 16, 8*t^5=8*t := by decide +kernel
    rw [←e x]
    dsimp [fifth,mul]
    linear_combination (20*y*z^4+10*y^4*z+60*x*y^2*z^2+20*x^2*z^3+10*x^2*y^3+20*x^3*y*z)*h16
  have hp' : 8*p=0 := by rw [← reduce p q r,hp,mul_zero]
  obtain ⟨b,hb⟩ := half p hp'
  have sh : (fifth (2*b,q,r)).2.2=2*(fifth (q,r,b)).1 := by
    dsimp [fifth,mul]; ring
  rw [hb,sh] at hr
  have hq' : 8*q=0 := by
    rw [← reduce q r b]
    linear_combination 2*hr
  obtain ⟨c,hc⟩ := half q hq'
  have sh' : (fifth (2*b,2*c,r)).2.1=8*(fifth (r,b,c)).1 := by
    dsimp [fifth,mul]; ring
  rw [hb,hc,sh',reduce] at hq
  exact ⟨hp',hq',hq⟩
set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem seed_parity {u v p q r:ℤ} (hu:u % 2=1) (h:seed u v p q r) :
    2∣p ∧ 2∣q ∧ r % 2=1 := by
  let φ : Tr ℤ → Tr (ZMod 16) := fun z => (z.1,z.2.1,z.2.2)
  have hφ (x y:Tr ℤ) : φ (mul x y)=mul (φ x) (φ y) := by
    dsimp [φ,mul];push_cast;rfl
  have hh := congrArg φ h
  unfold fifth at hh
  simp only [hφ] at hh
  change fifth ((p:ZMod 16),q,r)=((↑(0:ℤ)),↑(8*u:ℤ),↑(-8*v:ℤ)) at hh
  have h16 : (16:ZMod 16)=0 := by decide
  have ht := mod16 p q r (by rw [hh];simp) (by
    rw [hh]
    change ((8*u:ℤ):ZMod 16)=8
    rw [show u=1+2*(u/2) by omega]
    push_cast; linear_combination ((u/2:ℤ):ZMod 16)*h16)
    (by rw [hh];change 2*((-8*v:ℤ):ZMod 16)=0;push_cast;linear_combination -(v:ZMod 16)*h16)
  have even (x:ℤ) (h:8*(x:ZMod 16)=0) : 2∣x := by
    have h' : ((8*x:ℤ):ZMod 16)=0 := by push_cast;exact h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    norm_num at h'
    omega
  have hr := even (r-1) (by push_cast;rw [mul_sub,ht.2.2,mul_one,sub_self])
  exact ⟨even _ ht.1,even _ ht.2.1,by omega⟩
set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
def parameter (p q r:ℤ) : ℚ := -25*q*r/(p:ℚ)^2
set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem parameter_le {u v p q r:ℤ} (hu:u % 2=1) (hp:p≠0) (h:seed u v p q r) :
    ‖(parameter p q r:Q)‖ ≤ 1 := by
  obtain ⟨⟨P,rfl⟩,⟨Q',rfl⟩,hr⟩ := seed_parity hu h
  let A := P^3+20*P*Q'*r+20*Q'^3+5*r^3
  let B := 20*Q'^3*r+5*r^4+60*P*Q'*r^2
  have he : (2*P)^2*A + (2*Q')*B=0 := by
    have hh := trace_zero h
    unfold trace5 at hh
    dsimp [A,B]
    apply mul_left_cancel₀ (show (8:ℤ) ≠ 0 by decide)
    linear_combination hh
  have hb : B % 2=1 := by
    have hr4 : r^4 % 2=1 := by
      rw [show r^4=(r-1)*(r^3+r^2+r+1)+1 by ring,Int.add_emod,Int.mul_emod,show (r-1) % 2=0 by omega]
      norm_num
    rw [show B = 2*(10*Q'^3*r+2*r^4+30*P*Q'*r^2)+r^4 by unfold B;ring]
    omega
  have hb' : ‖(B:Q)‖=1 := by
    by_contra hn
    have hd := Padic.norm_intCast_lt_one_iff.mp ((Padic.norm_int_le_one B).lt_of_ne hn)
    norm_num at hd;omega
  have he' : ((parameter (2*P) (2*Q') r:ℚ):Q)*(B:Q)=((25*r*A:ℤ):Q) := by
    unfold parameter
    have hP : (2*P:ℤ)≠0 := hp
    have he'' : ((2*P:ℤ):Q)^2*A + ((2*Q':ℤ):Q)*B=0 := by exact_mod_cast he
    rw [Rat.cast_div,Rat.cast_pow,Rat.cast_intCast,Rat.cast_mul,Rat.cast_mul,Rat.cast_neg,
      Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_intCast,div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero _ (Int.cast_ne_zero.mpr hP))]
    push_cast at he'' ⊢
    linear_combination -25*(r:Q)*he''
  have hn := congrArg norm he'
  rw [norm_mul,hb',mul_one] at hn
  exact hn.trans_le (Padic.norm_int_le_one _)
set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem ratio_param {p q r:ℤ} (hp:p≠0) :
    300*ratio p q r=100+8*parameter p q r := by
  have hh : (p:ℚ)≠0 := by exact_mod_cast hp
  unfold ratio parameter
  field_simp;ring
set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
def R (S:Type) [CommRing S] : S[X] :=
    8*X^5 + 500*X^4 - 10000*X^3 + 71875*X^2 - 78125*X
set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem chart_eval (t:ℚ) : (g ℚ).eval (100+8*t) = 16^2*(625^2+16*(R ℚ).eval t) := by
  simp only [g,R,eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_ofNat]
  ring
set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem reduction {u v p q r:ℤ} (hu:u≠0) (hv:v≠0) (hodd:u % 2=1) (hs:seed u v p q r) :
    ∃ t z:ℚ, t≠0 ∧ t≠25 ∧ ‖(t:Q)‖≤1 ∧ z^2=625^2+16*(R ℚ).eval t := by
  obtain ⟨hp,_,_,hx,hy,y,he⟩ := curve_of_seed hu hv hs
  have ht := ratio_param (q:=q) (r:=r) hp
  refine ⟨parameter p q r,90000*y/16,fun hh => hy (by linarith),
    fun hh => hx (by linarith),parameter_le hodd hp hs,?_⟩
  have hn := to_model he
  rw [ht,chart_eval] at hn
  linear_combination hn/256
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Disk
end
section
-- C10ZeroSign
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Disk
open Filter Topology IsUltrametricDist Polynomial
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 7000 in
theorem norm16 : ‖(16:Q)‖=1/16 := by
  rw [show (16:Q)=2^4 by norm_num,norm_pow,show ‖(2:Q)‖=1/2 by simpa [one_div] using
    (Padic.norm_p (p:=2))]
  norm_num
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 7000 in
theorem sign {t z:ℚ} (ht:‖(t:Q)‖ ≤ 1) (he:z^2=625^2+16*(R ℚ).eval t) :
    ∃ w : ℚ, (w=z ∨ w= -z) ∧ w^2=625^2+16*(R ℚ).eval t ∧ ‖(w:Q)-625‖≤1/4 := by
  let T : ℤ_[2] := ⟨(t:Q),ht⟩
  have hr : ‖(((R ℚ).eval t:ℚ):Q)‖≤1 := by
    have h : (((R ℚ).eval t:ℚ):Q) = (((R ℤ_[2]).eval T : ℤ_[2]):Q) := by
      simp only [R,eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_ofNat]
      push_cast
      rfl
    rw [h];exact PadicInt.norm_le_one _
  have hn : ‖(z:Q)-625‖*‖((-z:ℚ):Q)-625‖ ≤ 1/16 := by
    have hm : ((z:Q)-625)*(((-z:ℚ):Q)-625) = -(16:Q)*(((R ℚ).eval t:ℚ):Q) := by
      rw [Rat.cast_neg]
      have hc := congrArg (fun x:ℚ => (x:Q)) he
      simp only [Rat.cast_pow,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] at hc
      linear_combination -hc
    rw [←norm_mul,hm,norm_mul,norm_neg,norm16]
    linarith
  by_cases h : ‖(z:Q)-625‖ ≤ 1/4
  · exact ⟨z,Or.inl rfl,he,h⟩
  exact ⟨-z,Or.inr rfl,by rw [neg_sq,he],by by_contra! h';push Not at h;nlinarith⟩
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Disk
end
section
-- C10ZeroInitial
open Polynomial IsUltrametricDist
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
open Disk Ch19
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem e_eq {α δ d e:ℚ} (h : U (-8*α) (16*(α^2-δ)) ∣
    (Ch19.V (32*(e-d*α)) (8*d))^2 - g ℚ) :
    2*d*e=5*α^4-33750*α^2+1518750*α-18984375+(10*α^2-11250)*δ+δ^2 := by
  have hh := (dvd_U _ _ _ _).mp h
  unfold r₁ at hh
  linear_combination -(hh.2)/256
set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem e_bound {α δ d e:ℚ} (ha:‖(α:Q)-1‖≤1/2) (hb:‖(δ:Q)‖≤1)
    (h : U (-8*α) (16*(α^2-δ)) ∣ (Ch19.V (32*(e-d*α)) (8*d))^2 - g ℚ) :
    ‖2*(d:Q)*e‖≤1 := by
  have hα : ‖(α:Q)‖≤1 := by
    rw [← sub_add_cancel (α:Q) 1]
    exact (norm_add_le_max _ _).trans (max_le (ha.trans (by norm_num)) (by simp))
  have hh : 2*(d:Q)*e =
      5*(α:Q)^4-33750*(α:Q)^2+1518750*(α:Q)-18984375+
        (10*(α:Q)^2-11250)*(δ:Q)+(δ:Q)^2 := by exact_mod_cast e_eq h
  have intBound (a : ℤ) : ‖(a:Q)‖≤1 := Padic.norm_int_le_one a
  have normAdd {x y:Q} (hx:‖x‖≤1) (hy:‖y‖≤1) : ‖x+y‖≤1 :=
    (norm_add_le_max _ _).trans (max_le hx hy)
  have normSub {x y:Q} (hx:‖x‖≤1) (hy:‖y‖≤1) : ‖x-y‖≤1 := by
    rw [sub_eq_add_neg]; exact normAdd hx (by simpa using hy)
  have normMul {x y:Q} (hx:‖x‖≤1) (hy:‖y‖≤1) : ‖x*y‖≤1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (by simpa using hy)
  have normPow {x:Q} (hx:‖x‖≤1) (n:ℕ) : ‖x^n‖≤1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  rw [hh]
  refine normAdd (normAdd (normSub (normAdd (normSub ?_ ?_) ?_) ?_)
    (normMul (normSub ?_ ?_) hb)) (normPow hb _)
  · exact normMul (intBound 5) (normPow hα _)
  · exact normMul (intBound 33750) (normPow hα _)
  · exact normMul (intBound 1518750) hα
  · exact intBound 18984375
  · exact normMul (intBound 10) (normPow hα _)
  · exact intBound 11250
set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem norm2 : ‖(2:Q)‖=1/2 := by
  simpa [one_div] using (Padic.norm_p (p:=2))
set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem parity (x:Q) (hx:‖x‖≤1) : ‖x‖≤1/2 ∨ ‖x-1‖≤1/2 := by
  let i : ℤ_[2] := ⟨x,hx⟩
  have he : PadicInt.toZMod i = 0 ∨ PadicInt.toZMod i=1 := by
    generalize PadicInt.toZMod i = j
    revert j
    decide
  have hn (z : ℤ_[2]) (hz : z∈IsLocalRing.maximalIdeal ℤ_[2]) : ‖(z:Q)‖≤1/2 := by
    rw [PadicInt.maximalIdeal_eq_span_p] at hz
    have h := (PadicInt.norm_le_pow_iff_mem_span_pow z 1).mpr (by simpa using hz)
    change ‖(z:Q)‖ ≤ (2:ℝ)^(-(1:ℕ):ℤ) at h
    convert h using 1
    norm_num
  have hh := PadicInt.toZMod_spec i
  rcases he with h|h
  · rw [h,ZMod.cast_zero,sub_zero] at hh
    exact Or.inl (hn i hh)
  · have hs : (ZMod.cast (1:ZMod 2):ℤ_[2])=1 := rfl
    rw [h,hs] at hh
    exact Or.inr (hn (i-1) hh)
set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem odd_square {x:Q} (hx:‖x‖=1) : ‖x^2-1‖≤1/4 := by
  have hh := parity x hx.le
  have h : ‖x-1‖≤1/2 := hh.resolve_left (by rw [hx]; norm_num)
  have h' : ‖x+1‖≤1/2 := by
    rw [show x+1=x-1+2 by ring]
    exact (norm_add_le_max ..).trans (max_le h (by rw [norm2]))
  rw [show x^2-1=(x-1)*(x+1) by ring,norm_mul]
  nlinarith [norm_nonneg (x-1),norm_nonneg (x+1)]
set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem scale {r:Q} (hr:r≠0) (hb:‖r‖≤1/2) :
    ∃ n:ℕ, ‖r/(2:Q)^n‖=1 := by
  have hv := (Padic.norm_le_one_iff_val_nonneg r).mp (hb.trans (by norm_num))
  refine ⟨r.valuation.toNat, ?_⟩
  rw [norm_div,norm_pow,norm2,Padic.norm_eq_zpow_neg_valuation hr,← Int.toNat_of_nonneg hv]
  rw [zpow_neg,zpow_natCast,one_div,inv_pow]
  exact div_self (ne_of_gt (by positivity))
set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem secant {t t₀ w z₀:ℚ} (hne:t≠t₀)
    (hw:w^2=625^2+16*(Disk.R ℚ).eval t)
    (hz₀:z₀^2=625^2+16*(Disk.R ℚ).eval t₀) :
    let α:=25+t+t₀
    let δ:=(t-t₀)^2
    let d:=(w+z₀)/(4*(t-t₀))
    let e:=(w-z₀)/4
    U (-8*α) (16*(α^2-δ)) ∣ (Ch19.V (32*(e-d*α)) (8*d))^2-g ℚ := by
  dsimp only
  let x : ℚ := 100+8*t
  let x₀ : ℚ := 100+8*t₀
  let v := Ch19.V (32*((w-z₀)/4-((w+z₀)/(4*(t-t₀)))*(25+t+t₀))) (8*((w+z₀)/(4*(t-t₀))))
  have hr : t-t₀≠0 := sub_ne_zero.mpr hne
  have hxx : x≠x₀ := by dsimp [x,x₀]; intro he; apply hne; linarith
  have he : U (-8*(25+t+t₀)) (16*((25+t+t₀)^2-(t-t₀)^2)) =
      (X-C x)*(X-C x₀) := by
    unfold U
    conv_rhs => simp only [sub_mul,mul_sub, ← map_mul]
    rw [show 16*((25+t+t₀)^2-(t-t₀)^2)=x*x₀ by dsimp [x,x₀];ring]
    rw [show -8*(25+t+t₀)=-(x+x₀) by dsimp [x,x₀];ring,map_neg,map_add]
    ring
  change U (-8*(25+t+t₀)) (16*((25+t+t₀)^2-(t-t₀)^2)) ∣ v^2-g ℚ
  rw [he]
  refine (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxx).isUnit).mul_dvd ?_ ?_
  · rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow]
    have hV : v.eval x = 16*w := by
      simp only [v,Ch19.V,eval_add,eval_mul,eval_C,eval_X,x]
      field_simp [hr]
      ring
    rw [hV,show x=100+8*t from rfl,chart_eval,←hw]
    ring
  · rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow]
    have hV : v.eval x₀ = -16*z₀ := by
      simp only [v,Ch19.V,eval_add,eval_mul,eval_C,eval_X,x₀]
      field_simp [hr]
      ring
    rw [hV,show x₀=100+8*t₀ from rfl,chart_eval,←hz₀]
    ring
set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
theorem start {t z:ℚ} (ht:‖(t:Q)‖≤1) (hz:z^2=625^2+16*(Disk.R ℚ).eval t)
    (hn:t≠0) (hn':t≠25) :
    ∃ (n:ℕ) (α δ d e:ℚ), ‖(α:Q)-1‖ ≤1/2 ∧ ‖(δ:Q)/4^n-1‖ ≤1/4 ∧
      ‖4*(δ:Q)*d^2‖=1 ∧
      U (-8*α) (16*(α^2-δ)) ∣ (Ch19.V (32*(e-d*α)) (8*d))^2 - g ℚ := by
  obtain ⟨w,_,hw,hw'⟩ := sign ht hz
  obtain ⟨t₀,z₀,hne,hpar,hα,hzc,hz₀⟩ :
      ∃ t₀ z₀:ℚ, t≠t₀ ∧ ‖(t:Q)-t₀‖≤1/2 ∧
        ‖((25+t+t₀:ℚ):Q)-1‖≤1/2 ∧ ‖(z₀:Q)-625‖≤1/4 ∧
        z₀^2=625^2+16*(Disk.R ℚ).eval t₀ := by
    have h24 : ‖(24:Q)‖≤1/2 := by
      rw [show (24:Q)=2*12 by norm_num,norm_mul,norm2]
      have h := Padic.norm_int_le_one (p:=2) (12:ℤ)
      norm_num at h
      linarith
    rcases parity (t:Q) ht with h|h
    · refine ⟨0,625,hn,by simpa using h,?_ ,by norm_num,by norm_num [Disk.R]⟩
      rw [show ((25+t+0:ℚ):Q)-1=(t:Q)+24 by push_cast;ring]
      exact (norm_add_le_max ..).trans (max_le h h24)
    · have h' : ‖(t:Q)-25‖ ≤1/2 := by
        rw [show (t:Q)-25=((t:Q)-1)-24 by ring,sub_eq_add_neg]
        exact (norm_add_le_max ..).trans (max_le h (by simpa using h24))
      refine ⟨25,50625,hn',by simpa using h',?_,?_,by norm_num [Disk.R]⟩
      · rw [show ((25+t+25:ℚ):Q)-1=((t:Q)-25)+74 by push_cast; ring]
        have hs : ‖(74:Q)‖≤1/2 := by
          rw [show (74:Q)=2*37 by norm_num,norm_mul,norm2]
          have hh := Padic.norm_int_le_one (p:=2) (37:ℤ)
          norm_num at hh
          linarith
        exact (norm_add_le_max ..).trans (max_le h' hs)
      · rw [show ((50625:ℚ):Q)-625=16*3125 by push_cast; norm_num,norm_mul,norm16]
        have hh := Padic.norm_int_le_one (p:=2) (3125:ℤ)
        norm_num at hh
        linarith
  have hr : (t:Q)-(t₀:Q)≠0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  obtain ⟨n,hnorm⟩ := scale hr hpar
  refine ⟨n,25+t+t₀,(t-t₀)^2,(w+z₀)/(4*(t-t₀)),(w-z₀)/4,hα, ?_, ?_, secant hne hw hz₀⟩
  · rw [show (((t-t₀)^2:ℚ):Q)/4^n-1=(((t:Q)-t₀)/2^n)^2-1 by
        push_cast; rw [div_pow,show (4:Q)=2^2 by norm_num,←pow_mul,←pow_mul, Nat.mul_comm 2 n]]
    exact odd_square hnorm
  · have h625 : ‖(625:Q)‖=1 := by
      have hh := (Padic.norm_intCast_lt_one_iff (p:=2) (k:=(625:ℤ))).not.mpr
        (by decide : ¬(2:ℤ) ∣ 625)
      have hb := Padic.norm_int_le_one (p:=2) 625
      norm_num at hh hb ⊢
      exact le_antisymm hb hh
    have hn1250 : ‖(1250:Q)‖=1/2 := by
      rw [show (1250:Q)=2*625 by norm_num,norm_mul,norm2,h625,mul_one]
    have hh : ‖((w:Q)-625)+((z₀:Q)-625)‖≤1/4 :=
      (norm_add_le_max ..).trans (max_le hw' hzc)
    have hsum : ‖(w:Q)+z₀‖=1/2 := by
      rw [show (w:Q)+z₀=(((w:Q)-625)+((z₀:Q)-625))+1250 by ring]
      rw [Padic.add_eq_max_of_ne (by rw [hn1250]; linarith),hn1250,max_eq_right (by linarith)]
    rw [show (4:Q)*(((t-t₀)^2:ℚ):Q)*((((w+z₀)/(4*(t-t₀)):ℚ):Q))^2=((w:Q)+z₀)^2/4 by
      push_cast
      field_simp [hr]]
    rw [norm_div,norm_pow,hsum,show (4:Q)=2^2 by norm_num,norm_pow,norm2]
    norm_num
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroValuationSquare
open IsUltrametricDist Polynomial
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private def At (x:L) (n:ℤ) : Prop := x≠0 ∧ v x=n
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private def Ge (x:L) (n:ℤ) : Prop := x=0 ∨ n≤v x
variable {x y:L} {n m:ℤ}
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem At.mul (a:At x n) (b:At y m) : At (x*y) (n+m) :=
  ⟨mul_ne_zero a.1 b.1,by rw [v_mul a.1 b.1,a.2,b.2]⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem At.neg (a:At x n) : At (-x) n := ⟨neg_ne_zero.mpr a.1,by rw [v_neg,a.2]⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem At.square (a:At x n) : At (x^2) (n+n) := by rw [pow_two];exact a.mul a
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem At.ge (a:At x n) : Ge x n := Or.inr a.2.ge
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem Ge.neg (a:Ge x n) : Ge (-x) n := by simp [Ge,v_neg] at *;exact a
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem Ge.weak (a:Ge x n) (h:m≤n) : Ge x m := a.imp_right (h.trans ·)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem Ge.mul (a:Ge x n) (b:Ge y m) : Ge (x*y) (n+m) := by
  by_cases hx:x=0
  · exact Or.inl (by rw [hx,zero_mul])
  by_cases hy:y=0
  · exact Or.inl (by rw [hy,mul_zero])
  exact Or.inr (by rw [v_mul hx hy]; exact add_le_add (a.resolve_left hx) (b.resolve_left hy))
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem Ge.add (a:Ge x n) (b:Ge y n) : Ge (x+y) n := by
  by_cases hx:x=0
  · rwa [hx,zero_add]
  by_cases hy:y=0
  · rwa [hy,add_zero]
  by_cases h:x+y=0
  · exact Or.inl h
  exact Or.inr ((le_min (a.resolve_left hx) (b.resolve_left hy)).trans (v_add_ge hx hy h))
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem At.add (a:At x n) (b:Ge y m) (h:n<m) : At (x+y) n := by
  by_cases hy:y=0
  · rwa [hy,add_zero]
  have l : v x < v y := a.2.trans_lt (h.trans_le (b.resolve_left hy))
  exact ⟨v_add_ne a.1 hy l,(v_add_eq a.1 hy l).trans a.2⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem At.sub (a:At x n) (b:Ge y m) (h:n<m) : At (x-y) n := by
  rw [sub_eq_add_neg]; exact a.add b.neg h
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem ge_rat {q:ℚ} {k:ℤ} (h:‖(q:ℚ_[2])‖≤(2:ℝ)^(-k)) :
    Ge (q:L) (5*k) := by
  by_cases hz:q=0
  · exact Or.inl (by rw [hz,Rat.cast_zero])
  exact Or.inr ((v_rat_iff hz k).mpr h)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem ge_int (z:ℤ) : Ge (z:L) 0 := by
  by_cases hz:z=0
  · exact Or.inl (by rw [hz,Int.cast_zero])
  exact Or.inr (by rw [v_int hz];positivity)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem at2 : At 2 5 := ⟨by norm_num,v_two⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem at1 : At 1 0 := ⟨one_ne_zero,v_one⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem atθ : At θ (-2) := ⟨theta_ne,v_theta⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem no_nearby {z a:L} (ha:At a n) (hd:At (z-a^2) m) (ho:Odd m)
    (hl:m < 10+2*n) : ¬IsSquare z := by
  rintro ⟨b,rfl⟩
  have eq : b*b-a^2=(b-a)*(b+a) := by ring
  rw [eq] at hd
  have hm := hd.2
  have h1 := left_ne_zero_of_mul hd.1
  have h2 := right_ne_zero_of_mul hd.1
  rw [v_mul h1 h2] at hm
  have h3 : v ((b+a) + -(b-a)) = 5+n := by
    rw [show b+a+ -(b-a)=2*a by ring];exact (at2.mul ha).2
  obtain ⟨t,ht⟩ := ho
  rcases lt_trichotomy (v (b-a)) (v (b+a)) with h|h|h
  · rw [add_comm,v_add_eq (neg_ne_zero.mpr h1) h2 (by rwa [v_neg]),v_neg] at h3
    omega
  · omega
  · rw [v_add_eq h2 (neg_ne_zero.mpr h1) (by rwa [v_neg])] at h3
    omega
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem dataα {α:ℚ} (ha:‖(α:ℚ_[2])-1‖≤1/2) :
    At (θ-(α:L)) (-2) ∧ Ge ((α:L)-50) 0 ∧ Ge (625-((α:L)-50)^2) 5 := by
  have h0 : Ge ((α:L)-1) 5 := by
    simpa using (ge_rat (k:=1) (q:=α-1) (by norm_num;simpa [one_div] using ha))
  have h1 : Ge (α:L) 0 := by
    rw [show (α:L)=(α-1:L)+1 by ring]
    exact (h0.weak (by decide)).add at1.ge
  have h2 : Ge ((α:L)-50) 0 := by
    rw [sub_eq_add_neg]; exact h1.add (by simpa using (ge_int (-50)).neg.neg)
  have h3 : Ge ((α:L)-50-1) 5 := by
    rw [show (α:L)-50-1=(α-1:L)+2*(-25) by ring]
    exact h0.add (at2.ge.mul (by simpa using ge_int (-25)))
  have h4 : Ge (625-((α:L)-50)^2) 5 := by
    rw [show 625-((α:L)-50)^2=2*312 + -((α-50-1)*(α-50+1)) by ring]
    exact (at2.ge.mul (by simpa using ge_int 312)).add (h3.mul (h2.add at1.ge)).neg
  exact ⟨atθ.sub h1 (by decide),h2,h4⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
private theorem dataδ {δ:ℚ} (hd:‖(δ:ℚ_[2])-1‖≤1/4) :
    Ge (δ:L) 0 ∧ Ge ((δ:L)+1) 5 ∧ At ((δ:L)+625) 5 := by
  have h0 : Ge ((δ:L)-1) 10 := by
    simpa using (ge_rat (k:=2) (q:=δ-1) (by norm_num;simpa [one_div] using hd))
  have h1 : Ge (δ:L) 0 := by
    rw [show (δ:L)=(δ-1:L)+1 by ring]
    exact (h0.weak (by decide)).add at1.ge
  have h2 : Ge ((δ:L)+1) 5 := by
    rw [show (δ:L)+1=(δ-1:L)+2 by ring]
    exact (h0.weak (by decide)).add at2.ge
  have h3 : At ((δ:L)+625) 5 := by
    have h313 : At 313 0 := ⟨by norm_num,by simpa using v_odd (n:=313) (by decide)⟩
    rw [show (δ:L)+625=2*313+(δ-1) by ring]
    exact (at2.mul h313).add h0 (by decide)
  exact ⟨h1,h2,h3⟩
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
theorem no_square {α δ:ℚ} (ha:‖(α:ℚ_[2])-1‖≤1/2) (hδ:‖(δ:ℚ_[2])-1‖≤1/4) :
    ¬ IsSquare (((θ-(α:L))^2-δ)) := by
  have ht := (dataα ha).1
  refine no_nearby (m:=3) (ht.add at1.ge (by decide)) ?_ (by decide) (by decide)
  rw [show (θ-(α:L))^2-δ-(θ-α+1)^2= -(2*(θ-α))-(δ+1) by ring]
  exact (at2.mul ht).neg.sub (dataδ hδ).2.1 (by decide)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 7000 in
set_option synthInstance.maxSize 2048 in
theorem no_product {α δ:ℚ} (ha:‖(α:ℚ_[2])-1‖≤1/2)
    (hδ:‖(δ:ℚ_[2])-1‖≤1/4 ∨ ‖(δ:ℚ_[2])‖≤1/4) :
    ¬ IsSquare (((θ-(α:L))^2-δ)*((θ-50)^2-625)) := by
  obtain ⟨ht,hk,hr⟩ := dataα ha
  have hg : At (θ-50) (-2) := atθ.sub (m:=0) (by simpa using ge_int 50) (by decide)
  rcases hδ with hd|hd
  · obtain ⟨a,_,c⟩ := dataδ hd
    refine no_nearby (m:=1) (ht.mul hg) ?_ (by decide) (by decide)
    rw [show ((θ-(α:L))^2-δ)*((θ-50)^2-625)-((θ-α)*(θ-50))^2=
      -((δ:L)+625)*(θ-α)^2 + (-(2*δ*(α-50)*(θ-α)) + δ*(625-((α:L)-50)^2)) by ring]
    exact (c.neg.mul ht.square).add (m:=3)
      ((((at2.ge.mul a).mul hk).mul ht.ge).neg.add ((a.mul hr).weak (by decide))) (by decide)
  · have a : Ge (δ:L) 10 := ge_rat (k:=2) (by norm_num;simpa [one_div] using hd)
    have h25 : At 25 0 := ⟨by norm_num,by simpa using v_odd (n:=25) (by decide)⟩
    have h50 : At 50 5 := by rw [show (50:L)=2*25 by norm_num];exact at2.mul h25
    have hj := atθ.sub h25.ge (by decide)
    have hf := hg.square.sub (m:=0) (by simpa using ge_int 625) (by decide)
    refine no_nearby (m:= -1) (ht.mul hj) ?_ (by decide) (by decide)
    rw [show ((θ-(α:L))^2-δ)*((θ-50)^2-625)-((θ-α)*(θ-25))^2=
      -(50*(θ-α)^2*(θ-25)) - δ*((θ-50)^2-625) by ring]
    exact ((h50.mul ht.square).mul hj).neg.sub (a.mul hf.ge) (by decide)
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroClosed
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
open Disk Polynomial
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

set_option maxHeartbeats 3100000 in
set_option maxRecDepth 9000 in
theorem must_halve {α δ d e:ℚ} (ha:‖(α:Q)-1‖≤1/2)
    (hδ:‖(δ:Q)-1‖≤1/4 ∨ ‖(δ:Q)‖≤1/4)
    (h:Ch19.U (-8*α) (16*(α^2-δ)) ∣ (Ch19.V (32*(e-d*α)) (8*d))^2-g ℚ) :
    IsSquare ((θ-(α:L))^2-δ) := by
  exact (dichotomy h).resolve_right (no_product ha hδ)
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 9000 in
theorem descend {n:ℕ} {α δ d e:ℚ} (ha:‖(α:Q)-1‖≤1/2)
    (hδ:‖(δ:Q)/4^n-1‖≤1/4) (hd:‖4*(δ:Q)*d^2‖=1)
    (h:Ch19.U (-8*α) (16*(α^2-δ)) ∣ (Ch19.V (32*(e-d*α)) (8*d))^2-g ℚ) :
    False := by
  induction n generalizing α δ d e with
  | zero =>
    rw [pow_zero,div_one] at hδ
    exact no_square ha hδ (must_halve ha (Or.inl hδ) h)
  | succ n ih =>
    have he := e_bound ha (delta_norm hδ).2 h
    obtain ⟨q,rfl⟩ : ∃ q:ℚ, δ=4*q := ⟨δ/4,by ring⟩
    have hq : ‖(q:Q)/4^n-1‖≤1/4 := by
      rw [Rat.cast_mul,Rat.cast_ofNat,pow_succ',mul_div_mul_left _ _ (by norm_num : (4:Q)≠0)] at hδ
      exact hδ
    obtain ⟨hq0,hq1⟩ := delta_norm hq
    have h0 : q≠0 := by exact_mod_cast hq0
    have hδ4 : ‖((4*q:ℚ):Q)‖≤1/4 := by rw [Rat.cast_mul,Rat.cast_ofNat,norm_mul,n4];linarith
    have hs := must_halve ha (Or.inr hδ4) h
    obtain ⟨b,c,e',d',z0,z1,z2,z3,f,h',_,_,ht,hf,hg,hd'⟩ :=
      tangent (mul_ne_zero (by norm_num) h0) h hs
    rw [Rat.cast_mul,Rat.cast_ofNat] at hs hd
    obtain ⟨hb,hc,hp⟩ := half_bounds (alpha_norm ha) hq1 h0 hd he hs ht hf hg hd'
    obtain ⟨ha',hδ'⟩ := advance ha hq hb hc
    apply ih _ _ _ h'
    · push_cast;exact ha'
    · push_cast;exact hδ'
    · push_cast;exact hp
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 9000 in
theorem classify {t z:ℚ} (ht:‖(t:Q)‖≤1) (hz:z^2=625^2+16*(Disk.R ℚ).eval t) :
    t=0 ∨ t=25 := by
  by_contra! hn
  obtain ⟨n,α,δ,d,e,ha,hδ,hd,h⟩ := start ht hz hn.1 hn.2
  exact descend ha hδ hd h
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 9000 in
theorem no_seed {u v p q r:ℤ} (hu:u≠0) (hv:v≠0) (hodd:u % 2=1)
    (hs:seed u v p q r) : False := by
  obtain ⟨_,_,hn,hn',ht,hz⟩ := reduction hu hv hodd hs
  exact (classify ht hz).elim hn hn'
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 9000 in
theorem no_alpha {u v:ℤ} (hu:u≠0) (hv:v≠0) (hodd:u % 2=1)
    {α:K} (hh:(u:K)-v*a=eps 0*α^5) : False := by
  obtain ⟨p,q,r,hs⟩ := of_extract hh
  exact no_seed hu hv hodd hs
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 9000 in
theorem nonzero_extract {u v z:ℤ} (hu:u≠0) (hv:v≠0) (hcop:IsCoprime u v)
    (hodd:u % 2=1) (hz:¬(3:ℤ)∣z) (heq:u^3-2*v^3=z^5) :
    ∃ (s:ℤ) (α:K), -2≤s ∧ s≤2 ∧ s≠0 ∧ α≠0 ∧ (u:K)-v*a=eps s*α^5 := by
  obtain ⟨s,α,hl,hr,ha,hh⟩ := extract hcop hodd hz heq
  refine ⟨s,α,hl,hr,?_,ha,hh⟩
  intro hs;subst s
  exact no_alpha hu hv hodd hh
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
