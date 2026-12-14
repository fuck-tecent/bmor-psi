import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.Affine

/- ProjAvg -/
section SourceProjAvg

namespace WangSieve.RPoint

open Finset
open scoped Classical ComplexConjugate

noncomputable section

def mass (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∑ x : RPoint q, if Primitive x then 1 else 0

variable {q d : ℕ} [NeZero q] [NeZero d]

lemma mass_def (q : ℕ) [NeZero q] :
    mass q = ∑ x : RPoint q, if Primitive x then 1 else 0 := by
  simp [mass, NeZero.ne q]

lemma mass_pos (q : ℕ) [NeZero q] : 0 < mass q := by
  rw [mass_def]
  exact Finset.sum_pos' (fun _ _ => by split <;> norm_num)
    ⟨eOne q,mem_univ _,by simp [primitive_eOne]⟩

lemma mass_ne (q : ℕ) [NeZero q] : (mass q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mass_pos q).ne'

def psi (q : ℕ) : ℝ := mass q / q.totient

lemma psi_pos (q : ℕ) [NeZero q] : 0 < psi q :=
  div_pos (mass_pos q) (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))

def cutoff (F : RPoint q → ℂ) (x : RPoint q) : ℂ := if Primitive x then F x else 0

def pavg (F : RPoint q → ℂ) : ℂ := (∑ x, cutoff F x) / (mass q : ℂ)

lemma pavg_smul (a : ℂ) (F : RPoint q → ℂ) :
    pavg (fun x => a * F x) = a * pavg F := by
  simp [pavg,cutoff,mul_ite,← mul_div_assoc,Finset.mul_sum]

lemma pavg_sum {ι : Type*} (A : Finset ι) (F : ι → RPoint q → ℂ) :
    pavg (fun x => ∑ i ∈ A, F i x) = ∑ i ∈ A, pavg (F i) := by
  simp only [pavg,cutoff,← sum_div]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by by_cases h : Primitive x <;> simp [h]

lemma pavg_sub (F G : RPoint q → ℂ) :
    pavg (fun x => F x - G x) = pavg F - pavg G := by
  unfold pavg
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by by_cases h : Primitive x <;> simp [cutoff,h]

lemma cut_sum (q : ℕ) [NeZero q] :
    (∑ x : RPoint q, cutoff (fun _ => 1) x) = (mass q : ℂ) := by
  simp [mass_def,cutoff]

lemma pavg_congr {F G : RPoint q → ℂ} (h : ∀ x, Primitive x → F x = G x) :
    pavg F = pavg G := by
  unfold pavg
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : Primitive x
  · simp [cutoff,hx,h x hx]
  · simp [cutoff,hx]

def fmass (k : d ∣ q) (v : RPoint d) : ℂ :=
  ∑ x : RPoint q, cutoff (fun y => if shrink k y = v then 1 else 0) x

lemma fmass_eq (k : d ∣ q) {v : RPoint d} (hv : Primitive v) :
    fmass k v = fmass k (eOne d) := by
  obtain ⟨σ,hσ,hvσ⟩ := primitive_fiberPerm k hv
  symm
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  simp [cutoff,hσ,hvσ]

lemma cut_sum_lift (k : d ∣ q) (G : RPoint d → ℂ) :
    (∑ x, cutoff (fun y => G (shrink k y)) x) =
      fmass k (eOne d) * ∑ v, cutoff G v := by
  have h (x : RPoint q) :
      cutoff (fun y => G (shrink k y)) x =
        ∑ v : RPoint d, cutoff (fun y => if shrink k y = v then 1 else 0) x * cutoff G v := by
    by_cases hx : Primitive x
    · rw [Finset.sum_eq_single (shrink k x)]
      · simp [cutoff,hx,hx.reduce k]
      · intro v _ hv
        simp [cutoff,Ne.symm hv]
      · simp
    · simp [cutoff,hx]
  simp_rw [h]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul]
  by_cases hv : Primitive v
  · rw [← fmass_eq k hv]
    rfl
  · simp [cutoff,hv]

lemma pavg_lift (k : d ∣ q) (G : RPoint d → ℂ) :
    pavg (fun y => G (shrink k y)) = pavg G := by
  have hm := cut_sum_lift k (fun _ => 1)
  rw [cut_sum,cut_sum] at hm
  unfold pavg
  rw [cut_sum_lift]
  rw [div_eq_div_iff (mass_ne _) (mass_ne _),hm]
  ring

end

end WangSieve.RPoint

end SourceProjAvg

/- ProjTop -/
section SourceProjTop

namespace WangSieve.RPoint

open Finset
open scoped Classical ComplexConjugate

noncomputable section

variable {q d e : ℕ}

structure Layer (F : RPoint q → ℂ) : Prop where
  invariant : ∀ (u : (ZMod q)ˣ) (x : RPoint q), F (scaleP ↑u x) = F x
  support : ∀ x, F x ≠ 0 → Primitive x

variable [NeZero q] [NeZero d] [NeZero e]

def fft (F : RPoint q → ℂ) (w : RPoint q) : ℂ :=
  ∑ x, F x * ZMod.stdAddChar (crossP x w)

structure Top (F : RPoint q → ℂ) : Prop extends Layer F where
  eigen : ∀ w, fft F w = (q:ℂ) * F w

lemma top_iff (F : RPoint q → ℂ) :
    Top F ↔ IsNew (fun x y => F (x,y)) := by
  have he (x y : ZMod q) :
      symFourier (fun a b => F (a,b)) x y = fft F (x,y) := by
    unfold symFourier fft
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  constructor
  · intro h
    refine ⟨fun u x y => h.invariant u (x,y),?_,fun x y => (he x y).trans (h.eigen (x,y))⟩
    intro x y hx
    obtain ⟨r,s,hr⟩ := h.support (x,y) hx
    exact ⟨r,s,by simpa [mul_comm] using hr⟩
  · rintro ⟨hs,hp,hf⟩
    refine ⟨⟨fun u x => hs u x.1 x.2,?_⟩,fun ⟨x,y⟩ => (he x y).symm.trans (hf x y)⟩
    rintro ⟨x,y⟩ hx
    obtain ⟨r,s,hr⟩ := hp x y hx
    exact ⟨r,s,by simpa [mul_comm] using hr⟩

variable {F : RPoint q → ℂ}

lemma if_right {p : Prop} [Decidable p] (a b : ℂ) :
    (if p then a * b else 0) = (if p then a else 0) * b := by split <;> simp

omit [NeZero q] in
lemma Layer.cutoff_eq (h : Layer F) : cutoff F = F := by
  funext x
  by_cases hx : Primitive x
  · simp [cutoff,hx]
  · simp [cutoff,hx,not_not.mp (mt (h.support x) hx)]

lemma Layer.avg_eq (h : Layer F) : pavg F = (∑ x, F x) / (mass q : ℂ) := by
  rw [pavg,h.cutoff_eq]

lemma Layer.pavg_mul (h : Layer F) (G : RPoint q → ℂ) :
    pavg (fun x => F x * G x) = (∑ x, F x * G x) / (mass q : ℂ) := by
  have hu : cutoff (fun x => F x * G x) = fun x => F x * G x := by
    funext x
    change (if Primitive x then F x * G x else 0) = F x * G x
    rw [if_right,show (if Primitive x then F x else 0) = F x from congrFun h.cutoff_eq x]
  rw [pavg,hu]

lemma Layer.fft_invariant (h : Layer F) (u : (ZMod q)ˣ) (w : RPoint q) :
    fft F (scaleP ↑u w) = fft F w := by
  refine Fintype.sum_equiv (scalePerm u) _ _ fun x => ?_
  change F x * ZMod.stdAddChar (crossP x (scaleP ↑u w)) =
    F (scaleP ↑u x) * ZMod.stdAddChar (crossP (scaleP ↑u x) w)
  rw [h.invariant,crossP_scaleP_left,crossP_scaleP_right]

lemma Layer.orbit_sum (h : Layer F) {v : RPoint q} (hv : Primitive v) :
    (∑ x, if crossP v x = 0 then F x else 0) = (q.totient:ℂ) * F v := by
  have hs : (∑ x, if crossP v x = 0 then F x else 0) =
      ∑ x ∈ univ.filter (fun x => Primitive x ∧ crossP v x = 0), F x := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : Primitive x
    · simp [hx]
    · simp [hx,not_not.mp (mt (h.support x) hx)]
  rw [hs]
  symm
  calc
    _ = ∑ _ : (ZMod q)ˣ, F v := by
      rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    _ = _ := by
      apply sum_bij (fun (u : (ZMod q)ˣ) _ => scaleP ↑u v)
      · intro u _
        simp [primitive_scaleP_iff,hv,crossP_scaleP_right]
      · exact fun _ _ _ _ hu => Units.ext (hv.scalar_inj hu)
      · intro w hw
        obtain ⟨_,hw,hz⟩ := mem_filter.mp hw
        obtain ⟨u,hu⟩ := (hv.crossP_zero_iff hw).mp hz
        exact ⟨u,mem_univ _,hu⟩
      · exact fun u _ => (h.invariant u v).symm

lemma Layer.reproduce (h : Layer F) {v : RPoint q} (hv : Primitive v) :
    pavg (fun x => F x * (if crossP v x = 0 then (psi q : ℂ) else 0)) = F v := by
  rw [h.pavg_mul]
  simp only [mul_ite,mul_zero,if_right]
  rw [← sum_mul,h.orbit_sum hv]
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  have hz : (q.totient:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [psi,Complex.ofReal_div,Complex.ofReal_natCast]
  field_simp [mass_ne q]

lemma sum_on_units (f : ZMod q → ℂ) (hf : ∀ a, f a ≠ 0 → IsUnit a) :
    ∑ a, f a = ∑ a : (ZMod q)ˣ, f ↑a := by
  rw [← sum_filter_of_ne (fun a (_ : a ∈ univ) => hf a)]
  symm
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
  · exact fun u _ => mem_filter.mpr ⟨mem_univ _,u.isUnit⟩
  · exact fun _ _ _ _ h => Units.ext h
  · intro y hy
    obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
    exact ⟨u,mem_univ _,hu⟩
  · exact fun _ _ => rfl

lemma Layer.sum_fft_line (h : Layer F) {v : RPoint q} (hv : Primitive v) :
    (∑ a : ZMod q, fft F (scaleP a v)) = (q:ℂ) * ((q.totient:ℂ) * F v) := by
  unfold fft
  rw [sum_comm,← h.orbit_sum hv,mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [crossP_scaleP_right,← mul_sum]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card,crossP_swap]
  simp only [neg_eq_zero]
  split_ifs <;> simp [mul_comm]

lemma Layer.top_of_fft_support (h : Layer F)
    (hf : ∀ v, fft F v ≠ 0 → Primitive v) : Top F := by
  refine ⟨h,?_⟩
  intro v
  by_cases hv : Primitive v
  · have he := h.sum_fft_line hv
    rw [sum_on_units _ (fun a ha => (hf _ ha).of_scaleP.1)] at he
    simp only [h.fft_invariant,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul] at he
    have hz : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    rw [mul_left_comm (q:ℂ)] at he
    exact mul_left_cancel₀ hz he
  · rw [not_not.mp (mt (hf v) hv),not_not.mp (mt (h.support v) hv),mul_zero]

end

end WangSieve.RPoint

end SourceProjTop

/- ProjOrth -/
section SourceProjOrth

namespace WangSieve.RPoint

open Finset
open scoped Classical ComplexConjugate

noncomputable section

variable {q d e : ℕ}

lemma crossP_add_right (u v w : RPoint q) :
    crossP u (v + w) = crossP u v + crossP u w := by simp [crossP]; ring

lemma Primitive.exists_transverse {w : RPoint q} (hw : Primitive w) :
    ∃ v, crossP w v = 1 := by
  obtain ⟨r,s,h⟩ := hw
  exact ⟨(-s,r),by simp only [crossP]; linear_combination h⟩

variable [NeZero q] [NeZero d] [NeZero e]

omit [NeZero e] in
lemma prim_shift_sum (h : d ∣ q) (k : e ∣ q) (hne : ¬ d ∣ e)
    (G : RPoint e → ℂ) {w : RPoint d} (hw : Primitive w) :
    (∑ v : RPoint q, ZMod.stdAddChar (crossP w (shrink h v)) * G (shrink k v)) = 0 := by
  obtain ⟨y,hy⟩ := hw.exists_transverse
  obtain ⟨x,hx⟩ := shrink_surjective h y
  let z := scaleP (e : ZMod q) x
  have hz : crossP w (shrink h z) = (e : ZMod d) := by
    simp [z,shrink_scaleP,hx,crossP_scaleP_right,hy,-ZMod.castHom_apply]
  have hz' : shrink k z = 0 := by
    simp [z,-ZMod.castHom_apply,scaleP,shrink]
  let a : ℂ := ZMod.stdAddChar (e : ZMod d)
  have ha : a ≠ 1 := by
    intro he
    apply hne
    rw [← ZMod.natCast_eq_zero_iff]
    exact ZMod.injective_stdAddChar (he.trans (AddChar.map_zero_eq_one _).symm)
  let S := fun v : RPoint q => ZMod.stdAddChar (crossP w (shrink h v)) * G (shrink k v)
  have heq : (∑ v, S v) * a = ∑ v, S v := by
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun v => ?_
    change S v * a = S (v + z)
    simp only [S,a,shrink_add,hz',add_zero,crossP_add_right,hz,AddChar.map_add_eq_mul]
    ring
  exact (mul_eq_zero.mp (show (∑ v, S v) * (a - 1) = 0 by rw [mul_sub,heq,mul_one,sub_self])).resolve_right
    (sub_ne_zero.mpr ha)

omit [NeZero e] in
lemma Top.sum_orth {F : RPoint d → ℂ} (hf : Top F) (h : d ∣ q) (k : e ∣ q)
    (hne : ¬ d ∣ e) (G : RPoint e → ℂ) :
    (∑ v : RPoint q, F (shrink h v) * G (shrink k v)) = 0 := by
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  apply (mul_eq_zero.mp (show (d:ℂ) * (∑ v, F (shrink h v) * G (shrink k v)) = 0 from ?_)).resolve_left hd
  rw [mul_sum]
  simp only [← mul_assoc,← hf.eigen,fft,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro w _
  simp only [mul_assoc,← mul_sum]
  by_cases hw : F w = 0
  · rw [hw,zero_mul]
  · rw [prim_shift_sum h k hne G (hf.support w hw),mul_zero]

omit [NeZero e] in
lemma Top.avg_orth {F : RPoint q → ℂ} (hf : Top F) (k : e ∣ q)
    (hne : ¬ q ∣ e) (G : RPoint e → ℂ) :
    pavg (fun v => F v * G (shrink k v)) = 0 := by
  rw [hf.toLayer.pavg_mul]
  simpa only [shrink_self,div_eq_zero_iff,mass_ne,or_false] using
    (show (∑ v, F (shrink (dvd_refl q) v) * G (shrink k v)) / (mass q:ℂ) = 0 by
      rw [hf.sum_orth (dvd_refl q) k hne G,zero_div])

omit [NeZero d] [NeZero e] in
lemma primitive_of_joint {v : RPoint q} (h : d ∣ q) (k : e ∣ q) (hq : q ∣ d * e)
    (hd : Primitive (shrink h v)) (he : Primitive (shrink k v)) :
    Primitive v := by
  let a := v.1.val
  let b := v.2.val
  have hv : ((a : ZMod q),(b : ZMod q)) = v := by simp [a,b]
  rw [← hv] at hd he ⊢
  simp only [shrink,map_natCast,primitive_natCast_iff] at hd he
  rw [primitive_natCast_iff]
  exact Nat.Coprime.of_dvd_right hq (hd.mul_right he)

lemma Top.cross_orth {F : RPoint d → ℂ} (hf : Top F)
    {G : RPoint e → ℂ} (hg : Layer G) (h : d ∣ q) (k : e ∣ q) (hne : ¬ d ∣ e) :
    pavg (fun v => F (shrink h v) * G (shrink k v)) = 0 := by
  let L := d.lcm e
  have hL : NeZero L := ⟨Nat.lcm_ne_zero (NeZero.ne d) (NeZero.ne e)⟩
  let a : d ∣ L := Nat.dvd_lcm_left d e
  let b : e ∣ L := Nat.dvd_lcm_right d e
  let l : L ∣ q := Nat.lcm_dvd h k
  have hl : pavg (fun v : RPoint L => F (shrink a v) * G (shrink b v)) = 0 := by
    have hcut : cutoff (fun v => F (shrink a v) * G (shrink b v)) =
        fun v => F (shrink a v) * G (shrink b v) := by
      funext x
      by_cases hx : F (shrink a x) * G (shrink b x) = 0
      · simp [cutoff,hx]
      obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hx
      have hp := primitive_of_joint a b (Nat.lcm_dvd_mul d e)
        (hf.support _ h1) (hg.support _ h2)
      simp [cutoff,hp]
    rw [pavg,hcut,hf.sum_orth a b hne G,zero_div]
  rw [← pavg_lift l] at hl
  simpa only [shrink_comp] using hl

omit [NeZero d] in
lemma cast_eq_of_shrink {a : ℕ} (h : d ∣ q) (he : q = a * d)
    {x y : ZMod q} (hx : ZMod.castHom h (ZMod d) x = ZMod.castHom h (ZMod d) y) :
    (a : ZMod q) * x = a * y := by
  have hz : ZMod.castHom h (ZMod d) (x-y) = 0 := by rw [map_sub,hx,sub_self]
  rw [← ZMod.natCast_zmod_val (x-y),map_natCast,ZMod.natCast_eq_zero_iff] at hz
  rw [← sub_eq_zero,← mul_sub,← ZMod.natCast_zmod_val (x-y),← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  exact dvd_trans (dvd_of_eq he) (Nat.mul_dvd_mul_left a hz)

lemma nonprimitive_factor {w : RPoint q} (hw : ¬ Primitive w) :
    ∃ (d : ℕ) (h : d ∣ q), ¬ q ∣ d ∧ ∃ G : RPoint d → ℂ,
      ∀ v, ZMod.stdAddChar (crossP v w) = G (shrink h v) := by
  let x := w.1.val
  let y := w.2.val
  let a := (x.gcd y).gcd q
  have hw' : ((x : ZMod q),(y : ZMod q)) = w := by simp [x,y]
  have ha : a ≠ 1 := by
    rw [← hw',primitive_natCast_iff,Nat.coprime_iff_gcd_eq_one] at hw
    exact hw
  obtain ⟨d,he⟩ : a ∣ q := Nat.gcd_dvd_right _ _
  have hd : d ∣ q := ⟨a,he.trans (Nat.mul_comm _ _)⟩
  have hn : ¬ q ∣ d := by
    intro hq
    have eq := Nat.dvd_antisymm hq hd
    subst d
    apply ha
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos q) (he.symm.trans (Nat.one_mul _).symm)
  obtain ⟨r,hr⟩ : a ∣ x := dvd_trans (Nat.gcd_dvd_left _ q) (Nat.gcd_dvd_left x y)
  obtain ⟨s,hs⟩ : a ∣ y := dvd_trans (Nat.gcd_dvd_left _ q) (Nat.gcd_dvd_right x y)
  have hscl : scaleP (a : ZMod q) ((r : ZMod q),(s : ZMod q)) = w := by
    simpa only [scaleP,← Nat.cast_mul,← hr,← hs] using hw'
  let j : RPoint d → RPoint q := fun z => Classical.choose (shrink_surjective hd z)
  have hj (z : RPoint d) : shrink hd (j z) = z :=
    Classical.choose_spec (shrink_surjective hd z)
  refine ⟨d,hd,hn,fun z => ZMod.stdAddChar (crossP (j z) w),?_⟩
  intro v
  congr 1
  rw [← hscl,crossP_scaleP_right,crossP_scaleP_right]
  apply cast_eq_of_shrink hd he
  rw [← shrink_crossP,← shrink_crossP,hj]

lemma Layer.top_of_orth {F : RPoint q → ℂ} (hf : Layer F)
    (ho : ∀ (d : ℕ) (h : d ∣ q), ¬ q ∣ d → ∀ G : RPoint d → ℂ,
      pavg (fun v => F v * G (shrink h v)) = 0) : Top F := by
  apply hf.top_of_fft_support
  intro w hw
  by_contra hn
  obtain ⟨d,h,hd,G,hG⟩ := nonprimitive_factor hn
  have hs := ho d h hd G
  rw [hf.pavg_mul,div_eq_zero_iff] at hs
  apply hw
  simp only [fft,hG]
  exact hs.resolve_right (mass_ne _)

end

end WangSieve.RPoint

end SourceProjOrth

/- ProjPair -/
section SourceProjPair

namespace WangSieve.RPoint

open Finset
open scoped Classical ComplexConjugate

noncomputable section

variable {q d : ℕ}

def arc (v x : RPoint q) : ℂ := if crossP v x = 0 then (psi q : ℂ) else 0

variable [NeZero q] [NeZero d]

lemma orbit_sum_eq (G : RPoint d → ℂ) {w : RPoint d} (hw : Primitive w) :
    (∑ u : (ZMod d)ˣ, G (scaleP ↑u w)) =
      ∑ v ∈ univ.filter Primitive, if crossP v w = 0 then G v else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun (u : (ZMod d)ˣ) _ => scaleP ↑u w)
  · intro u _
    simp [primitive_scaleP_iff,hw,crossP_scaleP_left]
  · exact fun _ _ _ _ hu => Units.ext (hw.scalar_inj hu)
  · intro v hv
    obtain ⟨hv,hz⟩ := mem_filter.mp hv
    obtain ⟨_,hv⟩ := mem_filter.mp hv
    rw [crossP_swap,neg_eq_zero] at hz
    obtain ⟨u,hu⟩ := (hw.crossP_zero_iff hv).mp hz
    exact ⟨u,mem_univ _,hu⟩
  · exact fun _ _ => rfl

omit [NeZero d] in
lemma Layer.mul_unit_avg {F : RPoint q → ℂ} (hf : Layer F)
    (k : d ∣ q) (G : RPoint d → ℂ) (u : (ZMod d)ˣ) :
    pavg (fun x => F x * G (scaleP ↑u (shrink k x))) =
      pavg (fun x => F x * G (shrink k x)) := by
  obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective k u
  rw [hf.pavg_mul,hf.pavg_mul]
  congr 1
  refine Fintype.sum_equiv (scalePerm v) _ _ fun x => ?_
  change _ = F (scaleP ↑v x) * G (shrink k (scaleP ↑v x))
  rw [hf.invariant,shrink_scaleP]
  rfl

lemma Layer.avg_arc_expansion {F : RPoint q → ℂ} (hf : Layer F)
    (k : d ∣ q) (G : RPoint d → ℂ) :
    (mass d:ℂ) * pavg (fun x => F x * G (shrink k x)) =
      ∑ v ∈ univ.filter Primitive, G v * pavg (fun x => F x * arc v (shrink k x)) := by
  have he : (mass d:ℂ) = (psi d:ℂ) * d.totient := by
    have hz : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
    rw [psi,Complex.ofReal_div,Complex.ofReal_natCast,div_mul_cancel₀ _ hz]
  have hs : (d.totient:ℂ) * pavg (fun x => F x * G (shrink k x)) =
      ∑ u : (ZMod d)ˣ, pavg (fun x => F x * G (scaleP ↑u (shrink k x))) := by
    simp only [hf.mul_unit_avg,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  rw [he,mul_assoc,hs,← pavg_sum,← pavg_smul]
  simp_rw [← pavg_smul]
  rw [← pavg_sum]
  apply pavg_congr
  intro x hx
  rw [← mul_sum,orbit_sum_eq G (hx.reduce k),mul_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold arc
  split_ifs <;> ring

lemma Layer.top_of_arcs {F : RPoint q → ℂ} (hf : Layer F)
    (ho : ∀ (d : ℕ) [NeZero d] (k : d ∣ q), ¬ q ∣ d → ∀ v : RPoint d, Primitive v →
      pavg (fun x => F x * arc v (shrink k x)) = 0) : Top F := by
  apply hf.top_of_orth
  intro d k hn G
  have : NeZero d := ⟨fun hd => NeZero.ne q (Nat.eq_zero_of_zero_dvd (hd ▸ k))⟩
  apply (mul_eq_zero.mp (show (mass d:ℂ) * pavg (fun x => F x * G (shrink k x)) = 0 from ?_)).resolve_left
    (mass_ne d)
  rw [hf.avg_arc_expansion]
  apply sum_eq_zero
  intro v hv
  rw [ho d k hn v (mem_filter.mp hv).2,mul_zero]

end

end WangSieve.RPoint

end SourceProjPair

/- ProjKernel -/
section SourceProjKernel

namespace WangSieve.RPoint

open Finset
open scoped Classical ComplexConjugate ArithmeticFunction.Moebius

noncomputable section

def congrKernel (q : ℕ) (D : ℤ) : ℝ := if (D : ZMod q) = 0 then psi q else 0

def kernel (q : ℕ) (D : ℤ) : ℝ :=
  ∑ t ∈ q.divisorsAntidiagonal, (μ t.1:ℝ) * congrKernel t.2 D

lemma kernel_sum (q : ℕ) (hq : 0 < q) (D : ℤ) :
    (∑ d ∈ q.divisors, kernel d D) = congrKernel q D :=
  (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => kernel d D) (g := fun d => congrKernel d D)).mpr (fun _ _ => rfl) q hq

lemma kernel_neg (q : ℕ) (D : ℤ) : kernel q (-D) = kernel q D := by
  simp [kernel,congrKernel]

variable {q d : ℕ}

lemma kernel_congr {D E : ℤ}
    (h : ∀ (d : ℕ), d ∣ q → ((D : ZMod d) = 0 ↔ (E : ZMod d) = 0)) :
    kernel q D = kernel q E := by
  apply sum_congr rfl
  intro t ht
  unfold congrKernel
  simp only [h _ (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ht))]

lemma kernel_periodic {D E : ℤ} (h : (D : ZMod q) = (E : ZMod q)) :
    kernel q D = kernel q E := by
  apply kernel_congr
  intro e he
  have hn := congrArg (ZMod.castHom he (ZMod e)) h
  rw [map_intCast,map_intCast] at hn
  rw [hn]

def term (v x : RPoint q) (d : ℕ) : ℂ := kernel d ((crossP v x).val:ℤ)

def atom (v : RPoint q) (x : RPoint q) : ℂ := cutoff (fun y => term v y q) x

variable [NeZero q] [NeZero d]

lemma term_full (v x : RPoint q) {D : ℤ} (hd : (D : ZMod q) = crossP v x) :
    term v x q = (kernel q D:ℂ) := by
  unfold term
  congr 1
  apply kernel_periodic (q := q)
  simp [hd]

lemma term_shrink (v x : RPoint q) (h : d ∣ q) :
    term v x d = term (shrink h v) (shrink h x) d := by
  symm
  apply term_full
  rw [shrink_crossP]
  have he := congrArg (ZMod.castHom h (ZMod d)) (ZMod.natCast_zmod_val (crossP v x))
  simpa only [map_natCast,Int.cast_natCast] using he

lemma term_atom {v x : RPoint q} (h : d ∣ q) (hx : Primitive x) :
    term v x d = atom (shrink h v) (shrink h x) := by
  rw [term_shrink v x h,atom,cutoff,ite_eq_left (hx.reduce h)]

omit [NeZero q] in
lemma atom_eq {v x : RPoint q} (hx : Primitive x) :
    atom v x = term v x q := by simp [atom,cutoff,hx]

lemma term_sum (v x : RPoint q) :
    (∑ d ∈ q.divisors, term v x d) = arc v x := by
  unfold term
  rw [← Complex.ofReal_sum,kernel_sum q (NeZero.pos q)]
  simp [congrKernel,arc,apply_ite Complex.ofReal]

lemma term_sub (v x : RPoint q) :
    term v x q = arc v x - ∑ d ∈ q.properDivisors, term v x d := by
  apply eq_sub_iff_add_eq.mpr
  rw [← sum_insert Nat.self_notMem_properDivisors,Nat.insert_self_properDivisors (NeZero.ne q)]
  exact term_sum _ _

lemma term_scaleP (v x : RPoint q) (u : (ZMod q)ˣ) :
    term v (scaleP ↑u x) q = term v x q := by
  unfold term
  congr 1
  apply kernel_congr
  intro d h
  have he (a : ZMod q) : (((a.val:ℤ) : ZMod d)) = ZMod.castHom h (ZMod d) a := by
    simpa only [map_natCast,Int.cast_natCast] using
      congrArg (ZMod.castHom h (ZMod d)) (ZMod.natCast_zmod_val a)
  rw [he,he,crossP_scaleP_right,map_mul]
  exact (ZMod.isUnit_cast_of_dvd h u).smul_eq_zero

lemma atom_layer (v : RPoint q) : Layer (atom v) := by
  constructor
  · intro u x
    simp only [atom,cutoff,primitive_scaleP_iff,term_scaleP]
  · intro x hx
    by_contra hn
    simp [atom,cutoff,hn] at hx

lemma term_swap (v x : RPoint q) : term v x q = term x v q := by
  rw [term_full v x (D := -((crossP x v).val:ℤ)) (by simp [crossP_swap v x]), kernel_neg]
  rfl

lemma atom_swap {v x : RPoint q} (hv : Primitive v) (hx : Primitive x) :
    atom v x = atom x v := by rw [atom_eq hx,atom_eq hv,term_swap]

end

end WangSieve.RPoint

end SourceProjKernel

/- ProjNew -/
section SourceProjNew

namespace WangSieve.RPoint

open Finset
open scoped Classical ComplexConjugate

noncomputable section

variable {q d e : ℕ}

lemma Layer.lift {F : RPoint d → ℂ} (h : Layer F) (k : d ∣ q) :
    Layer (cutoff (fun x => F (shrink k x))) := by
  constructor
  · intro u x
    have he : ZMod.castHom k (ZMod d) (u : ZMod q) = (↑(ZMod.unitsMap k u):ZMod d) := rfl
    simp only [cutoff,primitive_scaleP_iff,shrink_scaleP,he,h.invariant]
  · intro x hx
    by_contra hn
    simp [cutoff,hn] at hx

variable [NeZero q] [NeZero d] [NeZero e]

lemma Layer.eval_sub {F : RPoint q → ℂ} (hf : Layer F) {v : RPoint q} (hv : Primitive v) :
    pavg (fun x => F x * atom v x) =
      F v - ∑ e ∈ q.properDivisors, pavg (fun x => F x * term v x e) := by
  rw [← pavg_sum]
  have ha := hf.reproduce hv
  change pavg (fun x => F x * arc v x) = F v at ha
  rw [← ha,← pavg_sub]
  apply pavg_congr
  intro x hx
  rw [atom_eq hx,term_sub,mul_sub,mul_sum]

lemma Top.eval {F : RPoint q → ℂ} (hf : Top F) {v : RPoint q} (hv : Primitive v) :
    pavg (fun x => F x * atom v x) = F v := by
  rw [hf.toLayer.eval_sub hv,sub_eq_self]
  apply sum_eq_zero
  intro e he
  have : NeZero e := ⟨(Nat.pos_of_mem_properDivisors he).ne'⟩
  obtain ⟨k,hlt⟩ := Nat.mem_properDivisors.mp he
  have hn : ¬ q ∣ e := fun hd => (Nat.not_lt.mpr (Nat.le_of_dvd (NeZero.pos e) hd)) hlt
  rw [← hf.avg_orth k hn (atom (shrink k v))]
  exact pavg_congr fun x hx => by rw [term_atom k hx]

lemma Top.cross_orth_ne {F : RPoint d → ℂ} (hf : Top F)
    {G : RPoint e → ℂ} (hg : Top G) (h : d ∣ q) (k : e ∣ q) (hne : d ≠ e) :
    pavg (fun v => F (shrink h v) * G (shrink k v)) = 0 := by
  by_cases hde : d ∣ e
  · have he : ¬ e ∣ d := fun hed => hne (Nat.dvd_antisymm hde hed)
    simpa only [mul_comm] using hg.cross_orth hf.toLayer k h he
  · exact hf.cross_orth hg.toLayer h k hde

lemma Top.lift_eval {F : RPoint d → ℂ} (hf : Top F) (k : d ∣ q)
    {v : RPoint q} (hv : Primitive v) :
    pavg (fun x => F (shrink k x) * term v x d) = F (shrink k v) := by
  rw [← hf.eval (hv.reduce k),← pavg_lift k]
  exact pavg_congr fun x hx => by rw [term_atom k hx]

def Good (q : ℕ) : Prop :=
  ∀ [NeZero q], ∀ v : RPoint q, Primitive v → Top (atom v)

lemma Top.orth_atom {F : RPoint d → ℂ} (hf : Top F) (k : d ∣ q) (hlt : d < q)
    {v : RPoint q} (hv : Primitive v) (ih : ∀ e < q, Good e) :
    pavg (fun x => atom v x * F (shrink k x)) = 0 := by
  have he := (hf.toLayer.lift k).eval_sub hv
  have ht : pavg (fun x => atom v x * F (shrink k x)) =
       pavg (fun x => cutoff (fun y => F (shrink k y)) x * atom v x) := by
    exact pavg_congr fun x hx => by simp [cutoff,hx,mul_comm]
  rw [ht,he,cutoff,ite_eq_left hv,sub_eq_zero]
  symm
  rw [sum_eq_single_of_mem d (Nat.mem_properDivisors.mpr ⟨k,hlt⟩)]
  · rw [← hf.lift_eval k hv]
    exact pavg_congr fun x hx => by simp [cutoff,hx]
  · intro e hee hne
    have : NeZero e := ⟨(Nat.pos_of_mem_properDivisors hee).ne'⟩
    obtain ⟨l,helt⟩ := Nat.mem_properDivisors.mp hee
    have hg : Top (atom (shrink l v)) := ih e helt _ (hv.reduce l)
    rw [← hf.cross_orth_ne hg k l hne.symm]
    exact pavg_congr fun x hx => by simp only [cutoff,ite_eq_left hx,term_atom l hx]

lemma all_good (q : ℕ) : Good q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro _ v hv
    apply (atom_layer v).top_of_arcs
    intro d hd k hn u hu
    have hlt : d < q := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos q) k)
      (fun h => hn (dvd_of_eq h.symm))
    simp_rw [← term_sum u,mul_sum]
    rw [pavg_sum]
    apply sum_eq_zero
    intro e he
    have : NeZero e := ⟨(Nat.pos_of_mem_divisors he).ne'⟩
    have l := Nat.dvd_of_mem_divisors he
    have helt := lt_of_le_of_lt (Nat.le_of_dvd (NeZero.pos d) l) hlt
    have hg : Top (atom (shrink l u)) := ih e helt _ (hu.reduce l)
    rw [← hg.orth_atom (dvd_trans l k) helt hv ih]
    apply pavg_congr
    intro x hx
    rw [term_atom l (hx.reduce k),shrink_comp]

lemma atom_top {v : RPoint q} (hv : Primitive v) : Top (atom v) := all_good q v hv

lemma atom_inner {v w : RPoint q} (hv : Primitive v) (hw : Primitive w) :
    pavg (fun x => atom v x * atom w x) = term v w q := by
  rw [(atom_top hv).eval hw,atom_eq hw]

end

end WangSieve.RPoint

end SourceProjNew

/- ProjEnergy -/
section SourceProjEnergy

namespace WangSieve.RPoint

open Finset
open scoped Classical ComplexConjugate

noncomputable section

variable {q : ℕ} [NeZero q] {ι : Type*}

def energy (F : RPoint q → ℂ) : ℝ := (∑ x, ‖F x‖^2) / mass q

lemma energy_nonneg (F : RPoint q → ℂ) : 0 ≤ energy F :=
  div_nonneg (by positivity) (mass_pos q).le

lemma Layer.energy_eq {F : RPoint q → ℂ} (hf : Layer F) :
    (energy F : ℂ) = pavg (fun x => F x * conj (F x)) := by
  rw [hf.pavg_mul]
  simp only [energy,Complex.ofReal_div,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj]

lemma mul_avg_cs {F : RPoint q → ℂ} (hf : Layer F) (G : RPoint q → ℂ) :
    ‖pavg (fun x => F x * G x)‖ ^ 2 ≤ energy F * energy G := by
  rw [hf.pavg_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mass_pos q),div_pow]
  unfold energy
  rw [div_mul_div_comm,← sq (mass q)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _) ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma Top.sum {A : Finset ι} {G : ι → RPoint q → ℂ}
    (hg : ∀ i ∈ A, Top (G i)) (b : ι → ℂ) :
    Top (fun x => ∑ i ∈ A, b i * G i x) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u x
    exact sum_congr rfl fun i hi => by rw [(hg i hi).invariant]
  · intro x hx
    by_contra hn
    exact hx (sum_eq_zero fun i hi => by rw [not_not.mp (mt ((hg i hi).support x) hn),mul_zero])
  · intro w
    unfold fft
    simp only [sum_mul]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [mul_assoc,← mul_sum]
    change b i * fft (G i) w = _
    rw [(hg i hi).eigen,mul_left_comm]

def packet (A : Finset ι) (v : ι → RPoint q) (b : ι → ℂ) (x : RPoint q) : ℂ :=
  ∑ i ∈ A, b i * atom (v i) x

lemma packet_top {A : Finset ι} {v : ι → RPoint q}
    (hv : ∀ i ∈ A, Primitive (v i)) (b : ι → ℂ) : Top (packet A v b) :=
  Top.sum (G := fun i => atom (v i)) (fun i hi => atom_top (hv i hi)) b

lemma Top.against_packet {F : RPoint q → ℂ} (hf : Top F) {A : Finset ι} {v : ι → RPoint q}
    (hv : ∀ i ∈ A, Primitive (v i)) (b : ι → ℂ) :
    pavg (fun x => F x * packet A v b x) = ∑ i ∈ A, b i * F (v i) := by
  simp only [packet,mul_sum]
  rw [pavg_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← hf.eval (hv i hi),← pavg_smul]
  exact pavg_congr fun _ _ => by ring

omit [NeZero q] in
lemma conj_atom (v x : RPoint q) : conj (atom v x) = atom v x := by
  simp [atom,cutoff,term,apply_ite (conj : ℂ →+* ℂ)]

omit [NeZero q] in
lemma conj_packet (A : Finset ι) (v : ι → RPoint q) (b : ι → ℂ) (x : RPoint q) :
    conj (packet A v b x) = packet A v (fun i => conj (b i)) x := by
  simp [packet,conj_atom]

lemma packet_energy {A : Finset ι} {v : ι → RPoint q}
    (hv : ∀ i ∈ A, Primitive (v i)) (b : ι → ℂ) :
    (energy (packet A v b):ℂ) =
      ∑ i ∈ A, ∑ j ∈ A, conj (b i) * b j * term (v i) (v j) q := by
  have ht := packet_top hv b
  rw [ht.toLayer.energy_eq]
  simp only [conj_packet]
  rw [ht.against_packet hv]
  refine sum_congr rfl fun i hi => ?_
  unfold packet
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [atom_eq (hv i hi),term_swap,mul_assoc]

lemma Top.weighted_cs {F : RPoint q → ℂ} (hf : Top F) {A : Finset ι} {v : ι → RPoint q}
    (hv : ∀ i ∈ A, Primitive (v i)) (b : ι → ℂ) :
    ‖∑ i ∈ A, b i * F (v i)‖ ^ 2 ≤ energy F * energy (packet A v b) := by
  rw [← hf.against_packet hv b]
  exact mul_avg_cs hf.toLayer _

end

end WangSieve.RPoint

end SourceProjEnergy

/- ProjForms -/
section SourceProjForms

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate

noncomputable section

abbrev ZPoint := ℤ × ℤ

def red (q : ℕ) (v : ZPoint) : RPoint q := (v.1,v.2)

def det (v w : ZPoint) : ℤ := v.1 * w.2 - v.2 * w.1

def prim (v : ZPoint) : Prop := IsCoprime v.1 v.2

lemma prim.red_primitive {v : ZPoint} (hv : prim v) (q : ℕ) :
    Primitive (red q v) := IsCoprime.map hv (Int.castRingHom (ZMod q))

lemma red_cross (v w : ZPoint) (q : ℕ) :
    crossP (red q v) (red q w) = (det v w : ZMod q) := by
  simp [crossP,red,det]

lemma red_shrink (v : ZPoint) {q d : ℕ} (h : d ∣ q) :
    shrink h (red q v) = red d v := by simp [shrink,red,-ZMod.castHom_apply]

def kform (A : Finset ZPoint) (b : ZPoint → ℂ) (q : ℕ) : ℝ :=
  ∑ v ∈ A, ∑ w ∈ A, (conj (b v) * b w).re * kernel q (det v w)

def rowEnergy (q : ℕ) (F : RPoint q → ℂ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    energy F

lemma rowEnergy_eq {q : ℕ} [NeZero q] (F : RPoint q → ℂ) :
    rowEnergy q F = energy F := by simp [rowEnergy,NeZero.ne q]

lemma rowEnergy_nonneg (q : ℕ) (F : RPoint q → ℂ) : 0 ≤ rowEnergy q F := by
  by_cases h : q = 0
  · simp [rowEnergy,h]
  have : NeZero q := ⟨h⟩
  rw [rowEnergy_eq]
  exact energy_nonneg F

variable {A : Finset ZPoint} {I : Finset ℕ} {B : ℝ}

lemma kform_complex (hA : ∀ v ∈ A, prim v) (b : ZPoint → ℂ)
    (q : ℕ) [NeZero q] :
    (energy (packet A (red q) b) : ℂ) =
      ∑ v ∈ A, ∑ w ∈ A, conj (b v) * b w * (kernel q (det v w) : ℂ) := by
  rw [packet_energy (v := red q) (fun i hi => (hA i hi).red_primitive q)]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [term_full _ _ (red_cross v w q).symm]

lemma kform_packet (hA : ∀ v ∈ A, prim v) (b : ZPoint → ℂ)
    (q : ℕ) [NeZero q] :
    kform A b q = energy (packet A (red q) b) := by
  simpa [kform,Complex.re_sum] using congrArg Complex.re (kform_complex hA b q).symm

lemma kform_nonneg (hA : ∀ v ∈ A, prim v) (b : ZPoint → ℂ) (q : ℕ) :
    0 ≤ kform A b q := by
  by_cases h : q = 0
  · simp [kform,h,kernel]
  have : NeZero q := ⟨h⟩
  rw [kform_packet hA]
  exact energy_nonneg _

def DirectBound (I : Finset ℕ) (A : Finset ZPoint) (B : ℝ) : Prop :=
  ∀ b : ZPoint → ℂ, (∑ q ∈ I, kform A b q) ≤ B * ∑ v ∈ A, ‖b v‖^2

abbrev Family := (q : ℕ) → RPoint q → ℂ

def acts (I : Finset ℕ) (F : Family) (v : ZPoint) : ℂ :=
  ∑ q ∈ I, F q (red q v)

def NewOn (I : Finset ℕ) (F : Family) : Prop :=
  ∀ q ∈ I, ∀ [NeZero q], Top (F q)

def DualBound (I : Finset ℕ) (A : Finset ZPoint) (B : ℝ) : Prop :=
  ∀ F : Family, NewOn I F →
    (∑ v ∈ A, ‖acts I F v‖^2) ≤ B * ∑ q ∈ I, rowEnergy q (F q)

lemma directCs {ι : Type*} (s : Finset ι) (f : ι → ℂ) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, ‖f i‖^2 ≤ a i * b i) :
    ‖∑ i ∈ s, f i‖^2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, b i := by
  have hsum : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) := by
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun i hi => ?_)
    rw [← Real.sqrt_mul (ha i hi)]
    exact Real.le_sqrt_of_sq_le (h i hi)
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hsum _) ?_
  have h1 : (∑ i ∈ s, Real.sqrt (a i)^2) = ∑ i ∈ s, a i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
  have h2 : (∑ i ∈ s, Real.sqrt (b i)^2) = ∑ i ∈ s, b i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)
  have he := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
  rwa [h1,h2] at he

lemma energy_step {S D X : ℝ} (hs : 0 ≤ S) (hd : 0 ≤ D) (hx : 0 ≤ X)
    (h : S^2 ≤ X * (D * S)) : S ≤ D * X := by
  by_cases hz : 0 < S
  · apply le_of_mul_le_mul_right _ hz
    nlinarith only [h]
  rw [le_antisymm (not_lt.mp hz) hs]
  exact mul_nonneg hd hx


end

end WangSieve

end SourceProjForms

/- ProjBounds -/
section SourceProjBounds

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate

noncomputable section

variable {A : Finset ZPoint} {I : Finset ℕ} {B : ℝ}

lemma DirectBound.dual (h : DirectBound I A B) (hb : 0 ≤ B)
    (hI : ∀ q ∈ I, 0 < q) (hA : ∀ v ∈ A, prim v) : DualBound I A B := by
  intro F hF
  let S := ∑ v ∈ A, ‖acts I F v‖ ^ 2
  let b := fun v => conj (acts I F v)
  let E := fun q => ∑ v ∈ A, b v * F q (red q v)
  have hs : 0 ≤ S := by unfold S; positivity
  have he : (∑ q ∈ I, E q) = (S : ℂ) := by
    unfold E S b
    rw [sum_comm,Complex.ofReal_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    rfl
  have hx : 0 ≤ ∑ q ∈ I, rowEnergy q (F q) :=
    sum_nonneg fun q _ => rowEnergy_nonneg _ _
  have hc := directCs I E (a := fun q => rowEnergy q (F q)) (b := kform A b)
    (fun q _ => rowEnergy_nonneg _ _) (fun q _ => kform_nonneg hA _ q) (by
      intro q hq
      have : NeZero q := ⟨(hI q hq).ne'⟩
      rw [rowEnergy_eq,kform_packet hA]
      exact (hF q hq).weighted_cs (fun v hv => (hA v hv).red_primitive q) b)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at hc
  apply energy_step hs hb hx
  refine le_trans hc (mul_le_mul_of_nonneg_left ?_ hx)
  simpa [b,S] using h b

lemma DualBound.direct (h : DualBound I A B) (hb : 0 ≤ B)
    (hI : ∀ q ∈ I, 0 < q) (hA : ∀ v ∈ A, prim v) : DirectBound I A B := by
  intro b
  let F : Family := fun q => packet A (red q) b
  have hF : NewOn I F := by
    intro q _ _
    exact packet_top (fun v hv => (hA v hv).red_primitive q) b
  let S := ∑ q ∈ I, kform A b q
  have hs : 0 ≤ S := sum_nonneg fun q _ => kform_nonneg hA _ q
  have he : (∑ v ∈ A, conj (b v) * acts I F v) = (S : ℂ) := by
    unfold acts S
    simp only [mul_sum,Complex.ofReal_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    have : NeZero q := ⟨(hI q hq).ne'⟩
    rw [kform_packet hA,kform_complex hA]
    refine sum_congr rfl fun v hv => ?_
    unfold F packet
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [atom_eq ((hA v hv).red_primitive q),term_swap,term_full _ _ (red_cross v w q).symm,mul_assoc]
  have hx : 0 ≤ ∑ v ∈ A, ‖b v‖^2 := by positivity
  have hc := directCs A (fun v => conj (b v) * acts I F v) (a := fun v => ‖b v‖^2)
    (b := fun v => ‖acts I F v‖^2) (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun _ _ => by simp [mul_pow])
  have hsum : (∑ q ∈ I, rowEnergy q (F q)) = S := by
    refine sum_congr rfl fun q hq => ?_
    have : NeZero q := ⟨(hI q hq).ne'⟩
    rw [rowEnergy_eq,kform_packet hA]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at hc
  apply energy_step hs hb hx
  rw [← hsum] at hc ⊢
  exact le_trans hc (mul_le_mul_of_nonneg_left (h F hF) hx)

end

end WangSieve

end SourceProjBounds
