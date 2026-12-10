import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared6

section

namespace B33NonzeroShift

open Finset ZMod B33OffShortShift B33CrossCount B33WindowTranslate B33ZeroCompatibility
open B33TaggedRowTransform B33TagFrequency
open scoped Classical
noncomputable section

abbrev modulus (q d e f g : ℕ) : ℕ := q*(d.lcm (labels e f g))

def rowFactor (N : ℤ) (p q d e f g : ℕ) (k h : ℤ) [NeZero (modulus q d e f g)] : ℂ :=
  if hx : compatible N p q d e f g k then
    phase (modulus q d e f g) (-h*(Classical.choose hx).1)
  else 0

theorem rowFactor_of_hit {N : ℤ} {p q d e f g : ℕ} {k : ℤ} {x : Point} (h : ℤ)
    (hq : 0 < q) (hpq : p.Coprime q) (hpN : p.Coprime N.natAbs)
    (hqd : q.Coprime d) (hqf : q.Coprime f) (hx : (p:ℤ)*x.1+q*x.2=N)
    (ht : tagged p q d e f g x k) [NeZero (modulus q d e f g)] :
    rowFactor N p q d e f g k h = phase (modulus q d e f g) (-h*x.1) := by
  have hhit : compatible N p q d e f g k := ⟨x,hx,ht⟩
  let y := Classical.choose hhit
  have hy := Classical.choose_spec hhit
  have hpe : p.Coprime e := marker_coprime (k := 0) hpN hx (by simpa using ht.2.1)
  have hpg : p.Coprime g := marker_coprime hpN hx ht.2.2.2
  have hrow : onRow N p q d e f g k y.1 := ⟨y.2,hy.1,by simpa only [Prod.mk.eta] using hy.2⟩
  have hr := (onRow_residue y.1 hq hpq hqd hqf hpe hpg hx ht).mp hrow
  have hz : (y.1:ZMod (modulus q d e f g))=(x.1:ZMod (modulus q d e f g)) := by
    have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y.1-x.1) (modulus q d e f g)).mpr hr
    rwa [Int.cast_sub,sub_eq_zero] at h₀
  rw [rowFactor,dite_eq_left hhit]
  change phase (modulus q d e f g) (-h*y.1) = _
  simp only [phase,Int.cast_mul,Int.cast_neg,hz]

private theorem phase_shift {q M : ℕ} [NeZero (q*M)] (x h s : ℤ) :
    phase (q*M) (-h*(x-(q:ℤ)*s)) =
      phase (q*M) (-h*x)*phase (q*M) ((q:ℤ)*(h*s)) := by
  rw [show -h*(x-(q:ℤ)*s)= -h*x+(q:ℤ)*(h*s) by ring]
  simp only [phase,Int.cast_add,AddChar.map_add_eq_mul]

theorem rowFactor_shift {N : ℤ} {p q d e f g : ℕ} (k k₀ s h : ℤ)
    (hq : 0 < q) (hpq : p.Coprime q) (hpN : p.Coprime N.natAbs)
    (hqd : q.Coprime d) (hqf : q.Coprime f) (hd : (d:ℤ) ∣ s) (he : (e:ℤ) ∣ s)
    (hf : (f:ℤ) ∣ s-(k-k₀)) (hg : (g:ℤ) ∣ s-(k-k₀)) [NeZero (modulus q d e f g)] :
    rowFactor N p q d e f g k h =
      rowFactor N p q d e f g k₀ h*phase (modulus q d e f g) ((q:ℤ)*(h*s)) := by
  by_cases hx : compatible N p q d e f g k₀
  · obtain ⟨x,hline,htag⟩ := hx
    have hback : step p q s (step p q (-s) x)=x := by
      apply Prod.ext <;> dsimp [step] <;> ring
    have ht : tagged p q d e f g (step p q (-s) x) k :=
      (transport p q d e f g (step p q (-s) x) k k₀ s hd he hf hg).mpr (by rwa [hback])
    have hy := (same_line p q x (-s)).trans hline
    rw [rowFactor_of_hit h hq hpq hpN hqd hqf hy ht, rowFactor_of_hit h hq hpq hpN hqd hqf hline htag]
    simpa only [step,mul_neg,← sub_eq_add_neg] using
      (phase_shift (q := q) (M := d.lcm (labels e f g)) x.1 h s)
  · have hy : ¬compatible N p q d e f g k := by
      rintro ⟨x,hline,htag⟩
      exact hx ⟨step p q s x,(same_line p q x s).trans hline,
        (transport p q d e f g x k k₀ s hd he hf hg).mp htag⟩
    simp [rowFactor,hx,hy]

theorem wave_factor {N : ℤ} {q d e f g m₀ m₁ c₀ u r D r₁ b b₁ : ℕ}
    [NeZero (modulus q d e f g)] [NeZero (D*r₁)] [NeZero r₁] [NeZero r]
    (hq : 0 < q) (hqd : q.Coprime d) (hqf : q.Coprime f)
    (hd : d ∣ m₀) (he : e ∣ m₀) (hf : f ∣ m₁) (hg : g ∣ m₁)
    (h₀ : m₀=c₀*u) (h₁ : m₁=c₀*r) (hM : d.lcm (labels e f g)=m₀*r)
    (hr : r=D*r₁) (hb : b=D*b₁) (hcop : b₁.Coprime r₁)
    (V W base : ℤ) (hbez : (u:ℤ)*V+r*W=1) (S : Finset ℕ) (w : ℕ → ℂ) :
    ∃ v : (ZMod r₁)ˣ, ∀ p h : ℕ, p.Coprime q → p.Coprime N.natAbs →
      (∑ t ∈ S,w t*rowFactor N p q d e f g (base+(c₀:ℤ)*b*t) h) =
        rowFactor N p q d e f g base h*B33ShortFrequency.wave S w v (h:ZMod r₁) := by
  have hbez' : (u:ℤ)*V+((D*r₁:ℕ):ℤ)*W=1 := by exact_mod_cast (hr ▸ hbez)
  obtain ⟨v,hv⟩ := B33TagCompletion.reduced_shift_wave hcop (u:ℤ) V W hbez' S w
  have hphase (x : ℤ) :
      phase (modulus q d e f g) ((q:ℤ)*((m₀:ℤ)*x)) = phase (D*r₁) x := by
    have hn : NeZero (q*(m₀*r)) := ⟨by simpa only [modulus,hM] using NeZero.ne (modulus q d e f g)⟩
    have hm : NeZero (m₀*r) := ⟨fun h => hn.out (by simp [h])⟩
    calc
      _ = phase (q*(m₀*r)) ((q:ℤ)*((m₀:ℤ)*x)) := by simp only [modulus,hM]
      _ = phase (m₀*r) ((m₀:ℤ)*x) := phase_scale _
      _ = phase r x := phase_scale _
      _ = _ := by simp only [hr]
  refine ⟨v,?_⟩
  intro p h hpq hpN
  rw [← hv h,mul_sum]
  apply sum_congr rfl
  intro t _
  let s := (m₀:ℤ)*V*(b:ℤ)*t
  have hsd : (d:ℤ) ∣ s := (by exact_mod_cast hd : (d:ℤ) ∣ (m₀:ℤ)).trans
    ⟨V*(b:ℤ)*t,by dsimp [s]; ring⟩
  have hse : (e:ℤ) ∣ s := (by exact_mod_cast he : (e:ℤ) ∣ (m₀:ℤ)).trans
    ⟨V*(b:ℤ)*t,by dsimp [s]; ring⟩
  have hs : s-(base+(c₀:ℤ)*b*t-base)=(m₁:ℤ)*(-W*b*t) := by
    dsimp [s]
    rw [h₀,h₁,Nat.cast_mul,Nat.cast_mul]
    linear_combination (c₀:ℤ)*b*t*hbez
  have hsf : (f:ℤ) ∣ s-(base+(c₀:ℤ)*b*t-base) :=
    (by exact_mod_cast hf : (f:ℤ) ∣ (m₁:ℤ)).trans ⟨_,hs⟩
  have hsg : (g:ℤ) ∣ s-(base+(c₀:ℤ)*b*t-base) :=
    (by exact_mod_cast hg : (g:ℤ) ∣ (m₁:ℤ)).trans ⟨_,hs⟩
  rw [rowFactor_shift _ _ s h hq hpq hpN hqd hqf hsd hse hsf hsg,
    show (h:ℤ)*s=(m₀:ℤ)*((h:ℤ)*V*((D:ℤ)*b₁)*t) by dsimp [s]; rw [hb,Nat.cast_mul]; ring,
    hphase]
  ring

private theorem sum_nonzero_zmod {m : ℕ} [NeZero m] (F : ZMod m → ℂ) :
    (∑ z ∈ (univ : Finset (ZMod m)).erase 0,F z) =
      ∑ h ∈ Ico 1 m,F (h:ZMod m) := by
  classical
  apply sum_nbij' ZMod.val (fun h => (h:ZMod m))
  · intro z hz
    have hne := (mem_erase.mp hz).1
    exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (mt (val_eq_zero z).mp hne),val_lt z⟩
  · intro h hh
    have hz := val_natCast_of_lt (mem_Ico.mp hh).2
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro hn
    have hz0 := (val_eq_zero (h:ZMod m)).mpr hn
    rw [hz] at hz0
    have h1 := (mem_Ico.mp hh).1
    omega
  · intro z _
    exact natCast_zmod_val z
  · intro h hh
    exact val_natCast_of_lt (mem_Ico.mp hh).2
  · intro z _
    rw [natCast_zmod_val]

def windowCoefficient {m : ℕ} [NeZero m] (A : Finset ℤ) (W K h : ℕ) : ℂ :=
  B33FiniteWindow.transform A (fun _ => 1) (h:ZMod m) *
    B33WindowSmoothing.uniform m W (h:ZMod m)^K

theorem nonzeroFrequencies_eq_nat (N : ℤ) (p q d e f g : ℕ) (k : ℤ) (A : Finset ℤ) (W K : ℕ)
    [NeZero (modulus q d e f g)] :
    let m := modulus q d e f g
    B33ZeroAssembly.nonzeroFrequencies N p q d e f g k A W K =
      (m:ℂ)⁻¹*∑ h ∈ Ico 1 m,
        windowCoefficient (m := m) A W K h * rowFactor N p q d e f g k h := by
  dsimp only
  by_cases hx : compatible N p q d e f g k
  · have hm : q*(d.lcm (labels e f g)) ≠ 0 := NeZero.ne (modulus q d e f g)
    simp only [B33ZeroAssembly.nonzeroFrequencies,dite_eq_left hx,dite_eq_left hm,rowFactor]
    rw [sum_nonzero_zmod]
    congr 1
    apply sum_congr rfl
    intro h _
    simp only [windowCoefficient,phase,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
    have he : -((h:ZMod (modulus q d e f g)))*((Classical.choose hx).1:ZMod (modulus q d e f g)) =
        -((Classical.choose hx).1:ZMod (modulus q d e f g))*(h:ZMod (modulus q d e f g)) := by ring
    rw [he]
    ring
  · simp [B33ZeroAssembly.nonzeroFrequencies,rowFactor,hx]

end
end B33NonzeroShift

end

section

namespace B33NonzeroReciprocal

open B33TagFrequency B33NonzeroShift B33ZeroCompatibility ZMod
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical

private theorem row_phase_cast {A D C m c : ℕ} [NeZero m] [NeZero c] [NeZero C]
    (hm : m=A*C) (hc : c=D*C) (N p q α β P K V R h : ℤ)
    (hp : p*P+(c:ℤ)*K=1) (hR : N*P-q*(α+β)=(D:ℤ)*R) :
    phase m (-h*(q*α+A*V*R)) =
      (phase m (-h*q*α)*phase c (h*V*q*(α+β))) *
        reciprocalPhase c (-h*N*V) (p:ZMod c) := by
  subst m
  subst c
  exact row_phase N p q α β P K V R h hp hR

theorem rowFactor_reciprocal {N p q d e f g V : ℕ} {k α β T h : ℤ}
    [NeZero (modulus q d e f g)]
    (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hpN : p.Coprime N) (hqd : q.Coprime d) (hqf : q.Coprime f)
    (hαd : (d:ℤ) ∣ α) (hαf : (f:ℤ) ∣ α+k)
    (hβe : (e:ℤ) ∣ β) (hβg : (g:ℤ) ∣ β-k) :
    let A := d.lcm f
    let B := e.lcm g
    let D := A.gcd B
    let C := q*(B/D)
    let c := q*B
    ∀ [NeZero c], (((A/D:ℕ):ℤ)*V+(C:ℤ)*T=1) →
      rowFactor N p q d e f g k h =
        (phase (modulus q d e f g) (-h*q*α)*phase c (h*V*q*(α+β))) *
          (if (D:ℤ) ∣ (N:ℤ)-p*q*(α+β) then reciprocalPhase c (-h*N*V) (p:ZMod c) else 0) := by
  dsimp only
  intro hcn hV
  let A := d.lcm f
  let B := e.lcm g
  let D := A.gcd B
  let C := q*(B/D)
  let c := q*B
  let M := modulus q d e f g
  have hApos : 0 < A := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' hf.ne')
  have hBpos : 0 < B := Nat.pos_of_ne_zero (Nat.lcm_ne_zero he.ne' hg.ne')
  have hqA : q.Coprime A := (hqd.mul_right hqf).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  obtain ⟨hA,hC,hM,_⟩ := B33TagModuli.row_moduli (B := B) hApos hqA
  have hC₀ : 0 < C := Nat.mul_pos hq (Nat.div_pos
    (Nat.le_of_dvd hBpos (Nat.gcd_dvd_right A B)) (Nat.gcd_pos_of_pos_left _ hApos))
  have hm : M=A*C := by
    change q*(d.lcm (labels e f g))=A*C
    rw [← hM]
    congr 1
    simp only [A,B,labels,Nat.lcm_assoc]
    rw [← Nat.lcm_assoc f e g,Nat.lcm_comm f e,Nat.lcm_assoc]
  have hzA : (A:ℤ)=(D:ℤ)*((A/D:ℕ):ℤ) := by exact_mod_cast hA
  have hzC : (q:ℤ)*B=(D:ℤ)*(C:ℤ) := by exact_mod_cast hC
  have hzD : (D:ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_ne_zero_left hApos.ne' (n := B))
  have hDA : (D:ℤ) ∣ (A:ℤ) := by exact_mod_cast Nat.gcd_dvd_left A B
  have hDB : (D:ℤ) ∣ (q:ℤ)*B := ⟨C,hzC⟩
  have hit_constraints (hx : compatible N p q d e f g k) :
      p.Coprime c ∧ (D:ℤ) ∣ (N:ℤ)-p*q*(α+β) := by
    obtain ⟨x,hline,htag⟩ := hx
    have htag' := (tags_iff p q d e f g x k α β hαd hαf hβe hβg).mp htag
    have hp' : (q:ℤ)*B ∣ (p:ℤ)*x.1+p*q*β-N := by
      rw [← hline,show (p:ℤ)*x.1+p*q*β-((p:ℤ)*x.1+q*x.2)=-(q*(x.2-p*β)) by ring]
      apply dvd_neg.mpr
      exact mul_dvd_mul_left (q:ℤ) htag'.2
    exact ⟨B33TagModuli.row_marker_unit hpN hp',
      row_gate hDA hDB htag'.1 ⟨x.2,hline,htag'.2⟩⟩
  by_cases hpc : p.Coprime c
  · by_cases hgate : (D:ℤ) ∣ (N:ℤ)-p*q*(α+β)
    · let P := Nat.gcdA p c
      let K := Nat.gcdB p c
      have hbP : (p:ℤ)*P+((q:ℤ)*B)*K=1 := by
        have ht := Nat.gcd_eq_gcd_ab p c
        rw [hpc.gcd_eq_one,Nat.cast_one] at ht
        simpa [P,K,c,Nat.cast_mul] using ht.symm
      have hnum : (D:ℤ) ∣ (N:ℤ)*P-q*(α+β) := by
        rw [show (N:ℤ)*P-q*(α+β)=P*((N:ℤ)-p*q*(α+β))-((q:ℤ)*B)*(K*q*(α+β)) by
          linear_combination q*(α+β)*hbP]
        exact dvd_sub (dvd_mul_of_dvd_right hgate _) (dvd_mul_of_dvd_left hDB _)
      obtain ⟨R,hR⟩ := hnum
      let a := (q:ℤ)*α+(A:ℤ)*V*R
      obtain ⟨hrow,b,hline,hb⟩ := (row_residue (a := a) hzA hzC hzD hbP hV hR).mpr
        (by simp only [a,sub_self,dvd_zero])
      have ht := (tags_iff p q d e f g (a,b) k α β hαd hαf hβe hβg).mpr ⟨hrow,hb⟩
      have hpq : p.Coprime q := hpc.coprime_dvd_right (Nat.dvd_mul_right q B)
      rw [rowFactor_of_hit h hq hpq (by simpa only [Int.natAbs_natCast] using hpN)
        hqd hqf hline ht]
      change phase M (-h*a)=
        (phase M (-h*q*α)*phase c (h*V*q*(α+β))) *
          (if (D:ℤ) ∣ (N:ℤ)-p*q*(α+β) then reciprocalPhase c (-h*N*V) (p:ZMod c) else 0)
      rw [ite_eq_left hgate]
      have hbP' : (p:ℤ)*P+(c:ℤ)*K=1 := by simpa only [c,Nat.cast_mul] using hbP
      let hmNZ : NeZero M := ‹NeZero (modulus q d e f g)›
      let hcNZ : NeZero c := hcn
      let hCNZ : NeZero C := ⟨hC₀.ne'⟩
      have hph := @row_phase_cast A D C M c hmNZ hcNZ hCNZ hm hC (N:ℤ) (p:ℤ) (q:ℤ) α β P K V R h hbP' hR
      simpa only [Int.cast_natCast,a] using hph
    · have hno : ¬compatible N p q d e f g k := fun hx => hgate (hit_constraints hx).2
      change rowFactor N p q d e f g k h =
        (phase M (-h*q*α)*phase c (h*V*q*(α+β))) *
          (if (D:ℤ) ∣ (N:ℤ)-p*q*(α+β) then reciprocalPhase c (-h*N*V) (p:ZMod c) else 0)
      rw [rowFactor,dite_eq_right hno,ite_eq_right hgate,mul_zero]
  · have hno : ¬compatible N p q d e f g k := fun hx => hpc (hit_constraints hx).1
    have hnu : ¬IsUnit (p:ZMod c) := by rwa [ZMod.isUnit_iff_coprime]
    have hzero : reciprocalPhase c (-h*N*V) (p:ZMod c)=0 := by simp [reciprocalPhase,hnu]
    change rowFactor N p q d e f g k h =
      (phase M (-h*q*α)*phase c (h*V*q*(α+β))) *
        (if (D:ℤ) ∣ (N:ℤ)-p*q*(α+β) then reciprocalPhase c (-h*N*V) (p:ZMod c) else 0)
    simp only [rowFactor,dite_eq_right hno,hzero,ite_self,mul_zero]

end B33NonzeroReciprocal

end

section

namespace B33CoprimeWeil

open Finset ZMod ArithmeticFunction
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section

def gateTerm (c D V N : ℕ) [NeZero c] (s h : ℤ) (p : ℕ) : ℂ :=
  if (D:ℤ) ∣ (N:ℤ)-(p:ℤ)*s then reciprocalPhase c (-h*N*V) (p:ZMod c) else 0

def weilBound (c N : ℕ) (h : ℤ) (P : ℕ) : ℝ :=
  (1+(P:ℝ)/c)*
    ((3+2*Real.log c)*(c.divisors.card:ℝ)*Real.sqrt (c.gcd (h*N).natAbs)*Real.sqrt c)

private theorem weilBound_mono (c N : ℕ) (h : ℤ) {j P : ℕ} (hj : j ≤ P) :
    weilBound c N h j ≤ weilBound c N h P := by
  unfold weilBound
  have hjR : (j:ℝ) ≤ (P:ℝ) := by exact_mod_cast hj
  apply mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right hjR (Nat.cast_nonneg c)))
  have := Real.log_natCast_nonneg c
  positivity

private theorem weilBound_nonneg (c N : ℕ) (h : ℤ) (P : ℕ) :
    0 ≤ weilBound c N h P := by
  unfold weilBound
  have := Real.log_natCast_nonneg c
  positivity

private theorem inverse_nat {c d : ℕ} [NeZero c] (hd : d.Coprime c) :
    ∃ v : ℕ, v.Coprime c ∧ (d:ZMod c)*(v:ZMod c)=1 := by
  let u := ZMod.unitOfCoprime d hd
  refine ⟨((↑(u⁻¹):ZMod c)).val,ZMod.val_coe_unit_coprime u⁻¹,?_⟩
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime d hd, ← Units.val_mul, mul_inv_cancel]
  rfl

theorem coprime_gated_prefix {c D V N A : ℕ} [NeZero c] (hD : D ∣ c) (hV : V.Coprime c)
    (hN : 0 < N) (hA : 0 < A) (s h : ℤ) (P : ℕ) :
    ‖∑ j ∈ range P,if (A+j).Coprime N then gateTerm c D V N s h (A+j) else 0‖ ≤
      (N.divisors.card:ℝ)*weilBound c N h P := by
  have hpart :
      (∑ j ∈ range P,if (A+j).Coprime N then gateTerm c D V N s h (A+j) else 0) =
        ∑ p ∈ Ico A (A+P),if p.Coprime N then gateTerm c D V N s h p else 0 := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  rw [hpart,B33RowCoprimeCompletion.coprime_interval hA (by omega) hN]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ N.divisors,weilBound c N h P := by
      apply sum_le_sum
      intro d hd
      let a := (A-1)/d+1
      let b := (A+P-1)/d+1
      have hd₀ := Nat.pos_of_mem_divisors hd
      have hLen : b-a ≤ P := by
        have ht := B33RowCoprimeCompletion.multiples_interval hA (by omega : 0 < A+P) hd₀
          (fun _ => (1:ℕ))
        simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico] at ht
        have hcard : ((Ico A (A+P)).filter (fun p => d ∣ p)).card=b-a := by exact_mod_cast ht
        rw [← hcard]
        exact (card_filter_le _ _).trans_eq (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])
      have hinner : ‖∑ j ∈ Ico a b,gateTerm c D V N s h (d*j)‖ ≤ weilBound c N h P := by
        by_cases hdc : d.Coprime c
        · obtain ⟨v,hv,hdv⟩ := inverse_nat hdc
          have hres (j : ℕ) :
              gateTerm c D V N s h (d*j) =
                gateTerm c D (V*v) N ((d:ℤ)*s) h j := by
            unfold gateTerm
            rw [B33RowCoprimeCompletion.rescale_unit (-h*N*V) d v j hdv,
              Nat.cast_mul,Nat.cast_mul]
            rw [show (d:ℤ)*j*s=(j:ℤ)*(d*s) by ring,
              show (-h*(N:ℤ)*V)*(v:ℤ)= -h*N*((V:ℤ)*v) by ring]
          simp_rw [hres]
          rw [sum_Ico_eq_sum_range]
          have hin := B33TagCompletion.gated_interval hD (hV.mul_left hv)
            (N:ℤ) ((d:ℤ)*s) h (a:ℤ) (b-a)
          apply (show ‖∑ j ∈ range (b-a),gateTerm c D (V*v) N ((d:ℤ)*s) h (a+j)‖ ≤
            weilBound c N h (b-a) by
              simpa only [gateTerm,weilBound,Nat.cast_add,Int.cast_natCast] using hin).trans
          exact weilBound_mono c N h hLen
        · simp only [gateTerm,B33RowCoprimeCompletion.rescale_nonunit _ d _ hdc,ite_self,sum_const_zero,norm_zero]
          exact weilBound_nonneg c N h P
      change ‖(moebius d:ℂ)*(∑ j ∈ Ico a b,gateTerm c D V N s h (d*j))‖ ≤ _
      rw [norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul (B33Kernel.moebius_abs_le d) hinner (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem smoothed_coprime_gate {c m D V W k N A : ℕ} [NeZero c] [NeZero m]
    (hD : D ∣ c) (hV : V.Coprime c) (hN : 0 < N) (hA : 0 < A)
    (hW : 0 < W) (hk : 0 < k) (hkm : k < m) (s h : ℤ)
    (P : ℕ) (lo hi : ℕ → ℕ) (hlo : Antitone lo) (hhi : Antitone hi) :
    let w := fun p => ∑ a ∈ Ico (lo p) (hi p), stdAddChar ((a:ZMod m)*(k:ZMod m))
    let row := fun j : ℕ => if (A+j).Coprime N then gateTerm c D V N s h (A+j) else 0
    ‖∑ p ∈ range P,B33WindowSmoothing.uniform m W (k:ZMod m)^3*w p*row p‖ ≤
      (min 1 ((m:ℝ)/(2 * min (k:ℝ) ((m:ℝ)-k) * W)))^3 *
        (((N.divisors.card:ℝ)*weilBound c N h P)*
          (((hi (P-1)-lo (P-1):ℕ):ℝ) +
          (((lo 0:ℝ)-lo (P-1))+((max (lo 0) (hi 0):ℝ)-max (lo (P-1)) (hi (P-1)))))) := by
  dsimp only
  apply B33WindowSmoothing.smoothed_moving_weight hW hk hkm 3 P _ lo hi hlo hhi
  intro j hj
  exact (coprime_gated_prefix hD hV hN hA s h j).trans
    (mul_le_mul_of_nonneg_left (weilBound_mono c N h hj) (by positivity))

end
end B33CoprimeWeil

end

section

namespace B33BaseFrequency

open Finset ZMod B33TagFrequency B33NonzeroShift B33NonzeroReciprocal B33CoprimeWeil
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
noncomputable section

theorem smoothed_base_bound {N q d e f g V W k A₀ : ℕ} {k₀ α β T h : ℤ}
    [NeZero (modulus q d e f g)]
    (hN : 0 < N) (hA₀ : 0 < A₀) (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hqd : q.Coprime d) (hqf : q.Coprime f)
    (hαd : (d:ℤ) ∣ α) (hαf : (f:ℤ) ∣ α+k₀)
    (hβe : (e:ℤ) ∣ β) (hβg : (g:ℤ) ∣ β-k₀)
    (hW : 0 < W) (hk : 0 < k) (hkm : k < modulus q d e f g)
    (P : ℕ) (lo hi : ℕ → ℕ) (hlo : Antitone lo) (hhi : Antitone hi) :
    let A := d.lcm f
    let B := e.lcm g
    let D := A.gcd B
    let C := q*(B/D)
    let c := q*B
    let m := modulus q d e f g
    let w := fun j => ∑ a ∈ Ico (lo j) (hi j), stdAddChar ((a:ZMod m)*(k:ZMod m))
    V.Coprime c → (((A/D:ℕ):ℤ)*V+(C:ℤ)*T=1) →
    ‖∑ j ∈ range P,if (A₀+j).Coprime N then
      B33WindowSmoothing.uniform m W (k:ZMod m)^3*w j*rowFactor N (A₀+j) q d e f g k₀ h
      else 0‖ ≤
      (min 1 ((m:ℝ)/(2*min (k:ℝ) ((m:ℝ)-k)*W)))^3 *
        (((N.divisors.card:ℝ)*weilBound c N h P)*
          (((hi (P-1)-lo (P-1):ℕ):ℝ) +
          (((lo 0:ℝ)-lo (P-1))+((max (lo 0) (hi 0):ℝ)-max (lo (P-1)) (hi (P-1)))))) := by
  dsimp only
  intro hcV hInv
  let A := d.lcm f
  let B := e.lcm g
  let D := A.gcd B
  let c := q*B
  let m := modulus q d e f g
  let s := (q:ℤ)*(α+β)
  letI hc : NeZero c := ⟨Nat.mul_ne_zero hq.ne' (Nat.lcm_ne_zero he.ne' hg.ne')⟩
  let w := fun j => ∑ a ∈ Ico (lo j) (hi j), stdAddChar ((a:ZMod m)*(k:ZMod m))
  let z := phase m (-h*q*α)*phase c (h*V*q*(α+β))
  let F := fun j : ℕ => if (A₀+j).Coprime N then gateTerm c D V N s h (A₀+j) else 0
  have hz : ‖z‖=1 := by simp only [z,phase,norm_mul,stdAddChar_norm,one_mul]
  have heq (j : ℕ) :
      (if (A₀+j).Coprime N then B33WindowSmoothing.uniform m W (k:ZMod m)^3*w j*
        rowFactor N (A₀+j) q d e f g k₀ h else 0) =
        z*(B33WindowSmoothing.uniform m W (k:ZMod m)^3*w j*F j) := by
    by_cases hp : (A₀+j).Coprime N
    · rw [ite_eq_left hp]
      have ht := rowFactor_reciprocal (V := V) (T := T) (h := h)
        hq hd he hf hg hp hqd hqf hαd hαf hβe hβg hInv
      rw [ht]
      simp only [z,F,ite_eq_left hp,gateTerm,s,Nat.cast_add]
      rw [show ((A₀:ℤ)+j)*q*(α+β)=((A₀:ℤ)+j)*(q*(α+β)) by ring]
      ring
    · simp [hp,F]
  change ‖∑ j ∈ range P,if (A₀+j).Coprime N then
    B33WindowSmoothing.uniform m W (k:ZMod m)^3*w j*rowFactor N (A₀+j) q d e f g k₀ h else 0‖ ≤ _
  simp_rw [heq]
  rw [← mul_sum,norm_mul,hz,one_mul]
  have hD : D ∣ c := (Nat.gcd_dvd_right A B).trans (Nat.dvd_mul_left B q)
  exact smoothed_coprime_gate hD hcV hN hA₀ hW hk hkm s h P lo hi hlo hhi

end
end B33BaseFrequency

end

section

namespace B33GcdFrequency
open Finset B33ShortFrequency
open scoped Classical
noncomputable section

private theorem multiples_card (H d : ℕ) :
    ((Icc 1 H).filter (fun h => d ∣ h)).card ≤ H/d := by
  let S := (Icc 1 H).filter (fun h => d ∣ h)
  have hq (h : ℕ) (hh : h ∈ S) : d*(h/d)=h := Nat.mul_div_cancel' (mem_filter.mp hh).2
  have hinj : Set.InjOn (fun h => h/d) (S : Set ℕ) := by
    intro h hh k hk he
    simpa only [hq h hh,hq k hk] using congrArg (fun z => d*z) he
  have hsub : S.image (fun h => h/d) ⊆ Icc 1 (H/d) := by
    intro t ht
    obtain ⟨h,hh,rfl⟩ := mem_image.mp ht
    obtain ⟨h1,hH⟩ := mem_Icc.mp (mem_filter.mp hh).1
    have hz := hq h hh
    refine mem_Icc.mpr ⟨?_,Nat.div_le_div_right hH⟩
    cases he : h/d with
    | zero =>
      rw [he,mul_zero] at hz
      exact False.elim (Nat.ne_of_gt h1 hz.symm)
    | succ v => exact Nat.succ_le_succ (Nat.zero_le v)
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hsub).trans_eq (by simp [Nat.card_Icc])

theorem gcd_sum_le (H B : ℕ) (hB : 0 < B) :
    ∑ h ∈ Icc 1 H,h.gcd B ≤ H*B.divisors.card := by
  calc
    _ = ∑ h ∈ Icc 1 H,∑ d ∈ B.divisors,if d ∣ h then d.totient else 0 := by
      apply sum_congr rfl
      intro h hh
      rw [← sum_filter]
      have he : B.divisors.filter (fun d => d ∣ h) = (h.gcd B).divisors := by
        ext d
        simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hB.ne', (Nat.gcd_pos_of_pos_right h hB).ne',and_comm]
      rw [he,Nat.sum_totient]
    _ ≤ _ := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _d ∈ B.divisors,H := by
          apply sum_le_sum
          intro d hd
          rw [← sum_filter,sum_const,nsmul_eq_mul]
          exact (Nat.mul_le_mul (multiples_card H d) (Nat.totient_le d)).trans (Nat.div_mul_le_self H d)
        _ = _ := by simp [Nat.mul_comm]

theorem prefix_energy {r H : ℕ} [NeZero r] (S : Finset ℕ) (c : ℕ → ℂ) (u : (ZMod r)ˣ)
    (hS : ∀ k ∈ S,k < r) (hH : r ≤ H) :
    (∑ h ∈ Icc 1 H,‖wave S c u (h:ZMod r)‖^2) ≤ 2*(H:ℝ)*(∑ k ∈ S,‖c k‖^2) := by
  let I := Icc 1 H
  let B := range (H/r+1)
  let f := fun h : ℕ => h/r
  let E := ∑ k ∈ S,‖c k‖^2
  let a := fun h : ZMod r => ‖wave S c u h‖^2
  have hmap (h) (hh : h ∈ I) : f h ∈ B :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hh).2))
  change (∑ h ∈ I,a (h:ZMod r)) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap (fun h : ℕ => a (h:ZMod r))]
  calc
    _ ≤ ∑ b ∈ B,(r:ℝ)*E := by
      apply sum_le_sum
      intro b hb
      let V := I.filter (fun h => f h=b)
      have hinj : Set.InjOn (fun h : ℕ => (h:ZMod r)) (V : Set ℕ) := by
        intro x hx y hy he
        have hxy := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
        have h1 := (mem_filter.mp hx).2
        have h2 := (mem_filter.mp hy).2
        change x/r=b at h1
        change y/r=b at h2
        exact (Nat.mod_add_div x r).symm.trans (by rw [hxy,h1,←h2,Nat.mod_add_div])
      rw [← sum_image hinj]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)).trans_eq
        (complete_energy S c u hS)
    _ ≤ _ := by
      simp only [B,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      have h := Nat.div_mul_le_self H r
      have hr : (((H/r:ℕ):ℝ)+1)*r ≤ 2*(H:ℝ) := by
        have ha : (((H/r:ℕ):ℝ)*r) ≤ H := by exact_mod_cast h
        have hb : (r:ℝ) ≤ H := by exact_mod_cast hH
        linarith only [ha,hb]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hr (sum_nonneg fun _ _ => by positivity)

theorem gcd_weighted {r H B : ℕ} [NeZero r] (S : Finset ℕ) (c : ℕ → ℂ) (u : (ZMod r)ˣ)
    (hS : ∀ k ∈ S,k < r) (hH : r ≤ H) (hB : 0 < B) :
    (∑ h ∈ Icc 1 H,Real.sqrt (h.gcd B:ℝ)*‖wave S c u (h:ZMod r)‖)^2 ≤
      ((H:ℝ)*B.divisors.card)*(2*(H:ℝ)*(∑ k ∈ S,‖c k‖^2)) := by
  let a := fun h : ℕ => (h.gcd B:ℝ)
  let b := fun h : ℕ => ‖wave S c u (h:ZMod r)‖^2
  apply (sum_sq_le_sum_mul_sum_of_sq_le_mul (Icc 1 H) (f:=a) (g:=b)
    (fun _ _ => by dsimp [a]; positivity) (fun _ _ => by dsimp [b]; positivity)
    (fun _ _ => by dsimp [a,b]; rw [mul_pow,Real.sq_sqrt (by positivity)])).trans
  apply mul_le_mul _ (prefix_energy S c u hS hH) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  dsimp [a]
  exact_mod_cast gcd_sum_le H B hB

end
end B33GcdFrequency

end

section

namespace B33SmoothedFrequency

open Finset

private noncomputable def blockWeight (j : ℕ) : ℝ :=
  if j=0 then 1 else 4/((j:ℝ)*(j+1))

private theorem blockWeight_nonneg (j : ℕ) : 0 ≤ blockWeight j := by
  unfold blockWeight
  split_ifs <;> positivity

private theorem sum_blockWeight (L : ℕ) : ∑ j ∈ range (L+1),blockWeight j ≤ 5 := by
  have h (i : ℕ) :
      blockWeight (i+1) = 4*((((i:ℝ)+1)⁻¹)-(((i:ℝ)+1+1)⁻¹)) := by
    unfold blockWeight
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.cast_add, Nat.cast_one]
    have hi : 0 ≤ (i:ℝ) := by positivity
    field_simp
    ring
  rw [sum_range_succ', show blockWeight 0 = 1 by simp [blockWeight]]
  simp only [h, ← mul_sum]
  have ht := sum_range_sub' (fun i : ℕ => (((i:ℝ)+1)⁻¹)) L
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, inv_one] at ht
  rw [ht]
  have hL : 0 ≤ ((L:ℝ)+1)⁻¹ := by positivity
  linarith

theorem cubic_envelope {S H : ℕ} (hS : 0 < S) (a : ℕ → ℝ) (ha : ∀ h, 0 ≤ a h)
    (B : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ T ≥ S, ∑ h ∈ Icc 1 T,a h ≤ B*T) :
    ∑ h ∈ Icc 1 H,(min 1 ((S:ℝ)/h))^3*a h ≤ 5*(B*S) := by
  classical
  let I := Icc 1 H
  let L := H/S
  let f : ℕ → ℕ := fun h => h/S
  let w : ℕ → ℝ := fun h => (min 1 ((S:ℝ)/h))^3*a h
  have hmap (h : ℕ) (hh : h ∈ I) : f h ∈ range (L+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hh).2))
  have hSr : (0:ℝ) < S := by exact_mod_cast hS
  change ∑ h ∈ I,w h ≤ _
  rw [← sum_fiberwise_of_maps_to hmap w]
  calc
    _ ≤ ∑ j ∈ range (L+1), blockWeight j*(B*S) := by
      apply sum_le_sum
      intro j _
      let F := I.filter (fun h => f h=j)
      have hF : F ⊆ Icc 1 ((j+1)*S) := by
        intro h hh
        have hc := (mem_filter.mp hh).2
        have h1 := (mem_Icc.mp (mem_filter.mp hh).1).1
        have hu : h/S < j+1 := by simpa only [f,hc] using Nat.lt_succ_self j
        exact mem_Icc.mpr ⟨h1, (Nat.div_lt_iff_lt_mul hS).mp hu |>.le⟩
      have hs : S ≤ (j+1)*S := by
        simpa using Nat.mul_le_mul_right S (show 1 ≤ j+1 by omega)
      have hmass : ∑ h ∈ F,a h ≤ B*((j+1)*S : ℕ) :=
        (sum_le_sum_of_subset_of_nonneg hF (fun h _ _ => ha h)).trans (hprefix _ hs)
      change (∑ h ∈ F,w h) ≤ _
      by_cases hj : j=0
      · subst j
        have hm (h : ℕ) : w h ≤ a h := by
          apply mul_le_of_le_one_left (ha h)
          exact pow_le_one₀ (by positivity) (min_le_left _ _)
        rw [show blockWeight 0 = 1 by simp [blockWeight], one_mul]
        exact (sum_le_sum fun h _ => hm h).trans (by simpa using hmass)
      · have hjr : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
        have hm (h : ℕ) (hh : h ∈ F) : w h ≤ ((j:ℝ)⁻¹)^3*a h := by
          have h1 : 0 < (h:ℝ) := by exact_mod_cast (mem_Icc.mp (hF hh)).1
          have hc : j ≤ h/S := le_of_eq (mem_filter.mp hh).2.symm
          have hl : (j:ℝ)*S ≤ h := by exact_mod_cast (Nat.le_div_iff_mul_le hS).mp hc
          apply mul_le_mul_of_nonneg_right _ (ha h)
          apply pow_le_pow_left₀ (by positivity)
          apply (min_le_right _ _).trans
          rw [← one_div]
          exact (div_le_div_iff₀ h1 hjr).2 (by simpa [mul_comm] using hl)
        calc
          _ ≤ ∑ h ∈ F,((j:ℝ)⁻¹)^3*a h := sum_le_sum hm
          _ ≤ (((j:ℝ)⁻¹)^3)*(B*(((j+1)*S:ℕ):ℝ)) := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left hmass (by positivity)
          _ ≤ blockWeight j*(B*S) := by
            simp only [blockWeight, ite_eq_right hj, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            rw [show (j:ℝ)⁻¹ ^ 3 * (B * (((j:ℝ)+1)*S)) =
              ((j:ℝ)⁻¹ ^ 3*((j:ℝ)+1))*(B*S) by ring]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hj1 : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
            have hjp : 0 < (j:ℝ)+1 := by positivity
            rw [inv_pow, ← div_eq_inv_mul]
            apply (div_le_div_iff₀ (by positivity) (by positivity)).2
            have hsq : ((j:ℝ)+1)^2 ≤ (2*(j:ℝ))^2 :=
              pow_le_pow_left₀ hjp.le (by linarith) _
            calc
              _ = (j:ℝ)*((j:ℝ)+1)^2 := by ring
              _ ≤ (j:ℝ)*(2*(j:ℝ))^2 := mul_le_mul_of_nonneg_left hsq hjr.le
              _ = _ := by ring
    _ = (∑ j ∈ range (L+1),blockWeight j)*(B*S) := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_blockWeight L) (by positivity)

open B33ShortFrequency

theorem smoothed_gcd_wave {r S H B : ℕ} [NeZero r] (hS : r ≤ S)
    (hB : 0 < B) (A : Finset ℕ) (d : ℕ → ℂ) (u : (ZMod r)ˣ)
    (hA : ∀ j ∈ A,j < r) :
    (∑ h ∈ Icc 1 H, (min 1 ((S:ℝ)/h))^3 *
      (Real.sqrt (h.gcd B:ℝ)*‖wave A d u (h:ZMod r)‖)) ≤
      5*(Real.sqrt (2*(B.divisors.card:ℝ)*(∑ j ∈ A,‖d j‖^2))*S) := by
  apply cubic_envelope ((NeZero.pos r).trans_le hS) _ (fun _ => by positivity) _
    (Real.sqrt_nonneg _)
  intro T hT
  apply (sq_le_sq₀ (sum_nonneg (fun _ _ => by positivity)) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  convert B33GcdFrequency.gcd_weighted A d u hA (hS.trans hT) hB using 1
  ring

theorem smoothed_gcd {S H B : ℕ} (hS : 0 < S) (hB : 0 < B) :
    (∑ h ∈ Icc 1 H, (min 1 ((S:ℝ)/h))^3 * Real.sqrt (h.gcd B:ℝ)) ≤
      5*((B.divisors.card:ℝ)*S) := by
  apply cubic_envelope hS _ (fun _ => by positivity) _ (by positivity)
  intro T _
  calc
    _ ≤ ∑ h ∈ Icc 1 T,(h.gcd B:ℝ) := by
      apply sum_le_sum
      intro h _
      have hp := Nat.gcd_pos_of_pos_right h hB
      exact Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hp))
    _ ≤ _ := by
      rw [mul_comm]
      exact_mod_cast B33GcdFrequency.gcd_sum_le T B hB

end B33SmoothedFrequency

end

section

namespace B33NonzeroClasses

open Finset ZMod B33NonzeroShift B33ZeroCompatibility

def shiftPeriod (d e f g : ℕ) : ℕ :=
  ((d.lcm e).gcd (f.lcm g)).lcm ((d.lcm f).gcd (e.lcm g))

def frequencyPeriod (d e f g : ℕ) : ℕ :=
  let c₀ := (d.lcm e).gcd (f.lcm g)
  let r := (f.lcm g)/c₀
  r/(r.gcd (shiftPeriod d e f g/c₀))

theorem shiftPeriod_pos {d e f g : ℕ} (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    0 < shiftPeriod d e f g := by
  unfold shiftPeriod
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero
    (Nat.gcd_ne_zero_left (Nat.lcm_ne_zero hd.ne' he.ne'))
    (Nat.gcd_ne_zero_left (Nat.lcm_ne_zero hd.ne' hf.ne')))

theorem frequencyPeriod_pos {d e f g : ℕ} (hf : 0 < f) (hg : 0 < g) :
    0 < frequencyPeriod d e f g := by
  dsimp only [frequencyPeriod]
  let c₀ := (d.lcm e).gcd (f.lcm g)
  let r := (f.lcm g)/c₀
  have hm₁ : 0 < f.lcm g := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hf.ne' hg.ne')
  have hc₀ : 0 < c₀ := Nat.gcd_pos_of_pos_right _ hm₁
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hm₁ (Nat.gcd_dvd_right _ _)) hc₀
  exact Nat.div_pos (Nat.gcd_le_left _ hr) (Nat.gcd_pos_of_pos_left _ hr)

def shiftClass (J C k₀ : ℕ) : Finset ℕ :=
  (range (J/C+1)).filter (fun t => k₀+C*t ∈ Ico 1 J)

theorem split_by_period {R : Type*} [AddCommMonoid R] (J C : ℕ) (hC : 0 < C) (F : ℕ → R) :
    (∑ k ∈ Ico 1 J,F k) =
      ∑ k₀ ∈ range C,∑ t ∈ shiftClass J C k₀,F (k₀+C*t) := by
  classical
  have hmap (k : ℕ) (_ : k ∈ Ico 1 J) : k % C ∈ range C := mem_range.mpr (Nat.mod_lt _ hC)
  rw [← sum_fiberwise_of_maps_to hmap F]
  apply sum_congr rfl
  intro k₀ hk₀
  have h₀ := mem_range.mp hk₀
  have hdiv (t : ℕ) : (k₀+C*t)/C=t := by
    rw [Nat.add_mul_div_left _ _ hC,Nat.div_eq_of_lt h₀,Nat.zero_add]
  have hmod (t : ℕ) : (k₀+C*t) % C=k₀ := by
    rw [Nat.mul_comm C t,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h₀]
  apply sum_nbij' (fun k => k/C) (fun t => k₀+C*t)
  · intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
    have heq : k₀+C*(k/C)=k := by rw [← hk₂,Nat.mod_add_div]
    exact mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ico.mp hk₁).2.le)),
        by rwa [heq]⟩
  · intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).2,hmod t⟩
  · intro k hk
    rw [← (mem_filter.mp hk).2,Nat.mod_add_div]
  · intro t _
    exact hdiv t
  · intro k hk
    rw [← (mem_filter.mp hk).2,Nat.mod_add_div]

def triangleWeight (J C k₀ t : ℕ) : ℂ := ((J-(k₀+C*t):ℕ):ℂ)

theorem class_energy (J C k₀ : ℕ) :
    (∑ t ∈ shiftClass J C k₀,‖triangleWeight J C k₀ t‖^2) ≤
      ((J/C+1:ℕ):ℝ)*(J:ℝ)^2 := by
  have hc : ((shiftClass J C k₀).card:ℝ) ≤ ((J/C+1:ℕ):ℝ) := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range (J/C+1))
  calc
    _ ≤ ∑ _t ∈ shiftClass J C k₀,(J:ℝ)^2 := by
      apply sum_le_sum
      intro t _
      rw [triangleWeight,Complex.norm_natCast]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le J (k₀+C*t)) _
    _ = ((shiftClass J C k₀).card:ℝ)*(J:ℝ)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem actual_wave_factor {N : ℤ} {q d e f g : ℕ}
    [NeZero (modulus q d e f g)] [NeZero (frequencyPeriod d e f g)]
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hq : 0 < q) (hqd : q.Coprime d) (hqf : q.Coprime f) (J k₀ : ℕ) :
    let C := shiftPeriod d e f g
    ∃ v : (ZMod (frequencyPeriod d e f g))ˣ, ∀ p h : ℕ,
      p.Coprime q → p.Coprime N.natAbs →
      (∑ t ∈ shiftClass J C k₀,triangleWeight J C k₀ t*
        rowFactor N p q d e f g ((k₀:ℤ)+(C:ℤ)*t) h) =
        rowFactor N p q d e f g k₀ h *
          B33ShortFrequency.wave (shiftClass J C k₀) (triangleWeight J C k₀) v h := by
  dsimp only
  let m₀ := d.lcm e
  let m₁ := f.lcm g
  let c₀ := m₀.gcd m₁
  let r := m₁/c₀
  let C := shiftPeriod d e f g
  let b := C/c₀
  let D := r.gcd b
  let r₁ := frequencyPeriod d e f g
  have hm₀ : 0 < m₀ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne')
  have hm₁ : 0 < m₁ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hf.ne' hg.ne')
  have hc₀ : 0 < c₀ := Nat.gcd_pos_of_pos_left _ hm₀
  have hD : 0 < D := Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd hm₁
    (Nat.gcd_dvd_right m₀ m₁)) hc₀)
  obtain ⟨h₀,h₁,hM,hcop⟩ := B33TagModuli.shift_moduli (m₁ := m₁) hm₀
  have hcC : c₀ ∣ C := Nat.dvd_lcm_left _ _
  have hbC : c₀*b=C := Nat.mul_div_cancel' hcC
  have hrD : r=D*r₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r b)).symm
  have hbD : b=D*(b/D) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r b)).symm
  have hcopD : (b/D).Coprime r₁ := (Nat.coprime_div_gcd_div_gcd hD).symm
  have hr₁ : 0 < r₁ := frequencyPeriod_pos (d := d) (e := e) hf hg
  letI : NeZero (D*r₁) := ⟨(Nat.mul_pos hD hr₁).ne'⟩
  letI : NeZero r := ⟨(Nat.div_pos (Nat.le_of_dvd hm₁ (Nat.gcd_dvd_right m₀ m₁)) hc₀).ne'⟩
  have hmod : d.lcm (labels e f g)=m₀*r := by
    rw [hM]
    exact (Nat.lcm_assoc d e (f.lcm g)).symm
  have hbez := Nat.gcd_eq_gcd_ab (m₀/c₀) r
  rw [hcop.gcd_eq_one,Nat.cast_one] at hbez
  obtain ⟨v,hv⟩ := wave_factor (N := N) hq hqd hqf
    (Nat.dvd_lcm_left d e) (Nat.dvd_lcm_right d e) (Nat.dvd_lcm_left f g) (Nat.dvd_lcm_right f g)
    h₀ h₁ hmod hrD hbD hcopD _ _ (k₀:ℤ) hbez.symm (shiftClass J C k₀) (triangleWeight J C k₀)
  refine ⟨v,?_⟩
  have hz : ((m₀.gcd m₁:ℕ):ℤ)*(b:ℤ)=(C:ℤ) := by exact_mod_cast hbC
  simpa only [hz] using hv

theorem completed_class_identity {N : ℤ} {q d e f g : ℕ}
    [NeZero (modulus q d e f g)] [NeZero (frequencyPeriod d e f g)]
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hq : 0 < q) (hqd : q.Coprime d) (hqf : q.Coprime f)
    (J k₀ : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P,p.Coprime q ∧ p.Coprime N.natAbs)
    (A : ℕ → Finset ℤ) (W K : ℕ) :
    let C := shiftPeriod d e f g
    let m := modulus q d e f g
    ∃ v : (ZMod (frequencyPeriod d e f g))ˣ,
      (∑ p ∈ P,∑ t ∈ shiftClass J C k₀,triangleWeight J C k₀ t*
        B33ZeroAssembly.nonzeroFrequencies N p q d e f g ((k₀:ℤ)+(C:ℤ)*t) (A p) W K) =
      (m:ℂ)⁻¹*∑ h ∈ Ico 1 m,
        (∑ p ∈ P,windowCoefficient (m := m) (A p) W K h * rowFactor N p q d e f g k₀ h) *
        B33ShortFrequency.wave (shiftClass J C k₀) (triangleWeight J C k₀) v h := by
  dsimp only
  let C := shiftPeriod d e f g
  let m := modulus q d e f g
  let T := shiftClass J C k₀
  let w := triangleWeight J C k₀
  obtain ⟨v,hv⟩ := actual_wave_factor (N := N) hd he hf hg hq hqd hqf J k₀
  refine ⟨v,?_⟩
  simp_rw [nonzeroFrequencies_eq_nat]
  change (∑ p ∈ P,∑ t ∈ T,w t*((m:ℂ)⁻¹*∑ h ∈ Ico 1 m,
    windowCoefficient (m := m) (A p) W K h*rowFactor N p q d e f g ((k₀:ℤ)+(C:ℤ)*t) h)) = _
  have hin (p : ℕ) (hp : p ∈ P) :
      (∑ t ∈ T,w t*((m:ℂ)⁻¹*∑ h ∈ Ico 1 m,
        windowCoefficient (m := m) (A p) W K h*rowFactor N p q d e f g ((k₀:ℤ)+(C:ℤ)*t) h)) =
      (m:ℂ)⁻¹*∑ h ∈ Ico 1 m,windowCoefficient (m := m) (A p) W K h *
        (rowFactor N p q d e f g k₀ h*B33ShortFrequency.wave T w v h) := by
    simp_rw [mul_left_comm (w _), ← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    simp_rw [mul_left_comm (w _), ← mul_sum]
    rw [hv p h (hP p hp).1 (hP p hp).2]
  calc
    _ = ∑ p ∈ P,(m:ℂ)⁻¹*∑ h ∈ Ico 1 m,windowCoefficient (m := m) (A p) W K h *
        (rowFactor N p q d e f g k₀ h*B33ShortFrequency.wave T w v h) :=
      sum_congr rfl hin
    _ = _ := by
      rw [← mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro h _
      simp_rw [← mul_assoc,← sum_mul]
      rfl

end B33NonzeroClasses

end

section

namespace B33FrequencyFold

open Finset ZMod B33ShortFrequency
open scoped ComplexConjugate
noncomputable section

def distance (m h : ℕ) : ℕ := min h (m-h)

private theorem sum_reflection (m : ℕ) (f : ℕ → ℝ) :
    (∑ h ∈ Ico 1 m, f (m-h)) = ∑ h ∈ Ico 1 m,f h := by
  have hf (h : ℕ) (hh : h ∈ Ico 1 m) : m-h ∈ Ico 1 m := by
    obtain ⟨h₁,hm⟩ := mem_Ico.mp hh
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hi (h : ℕ) (hh : h ∈ Ico 1 m) : m-(m-h)=h := by
    obtain ⟨_,hm⟩ := mem_Ico.mp hh
    omega
  exact sum_nbij' (fun h => m-h) (fun h => m-h) hf hf hi hi (fun _ _ => rfl)

theorem folded_sum_le (m : ℕ) (f : ℕ → ℝ) (hf : ∀ h,0 ≤ f h) :
    (∑ h ∈ Ico 1 m,f (distance m h)) ≤ 2*(∑ h ∈ Ico 1 m,f h) := by
  calc
    _ ≤ ∑ h ∈ Ico 1 m,(f h+f (m-h)) := by
      apply sum_le_sum
      intro h _
      unfold distance
      by_cases he : h ≤ m-h
      · rw [min_eq_left he]
        exact le_add_of_nonneg_right (hf _)
      · rw [min_eq_right (by omega)]
        exact le_add_of_nonneg_left (hf _)
    _ = _ := by rw [sum_add_distrib,sum_reflection,two_mul]

theorem wave_norm_neg {r : ℕ} [NeZero r] (T : Finset ℕ) (w : ℕ → ℝ)
    (u : (ZMod r)ˣ) (h : ZMod r) :
    ‖wave T (fun t => (w t:ℂ)) u (-h)‖ = ‖wave T (fun t => (w t:ℂ)) u h‖ := by
  have hs : wave T (fun t => (w t:ℂ)) u (-h) = conj (wave T (fun t => (w t:ℂ)) u h) := by
    unfold wave
    simp_rw [map_sum,map_mul,Complex.conj_ofReal,← AddChar.map_neg_eq_conj,mul_neg]
  rw [hs,Complex.norm_conj]

theorem wave_norm_distance {r m h : ℕ} [NeZero r] (hrm : r ∣ m) (hm : h ≤ m)
    (T : Finset ℕ) (w : ℕ → ℝ) (u : (ZMod r)ˣ) :
    ‖wave T (fun t => (w t:ℂ)) u (h:ZMod r)‖ =
      ‖wave T (fun t => (w t:ℂ)) u (distance m h:ZMod r)‖ := by
  by_cases hh : h ≤ m-h
  · simp only [distance,min_eq_left hh]
  · have hn : ((m-h:ℕ):ZMod r)=-(h:ZMod r) := by
      rw [Nat.cast_sub hm,(ZMod.natCast_eq_zero_iff m r).mpr hrm,zero_sub]
    rw [distance,min_eq_right (by omega),hn,wave_norm_neg]

theorem folded_wave_bound {r m c S : ℕ} [NeZero r] (hrm : r ∣ m) (hc : 0 < c)
    (hrS : r ≤ S) (T : Finset ℕ) (hw : ∀ t ∈ T,t < r) (w : ℕ → ℝ) (u : (ZMod r)ˣ) :
    (∑ h ∈ Ico 1 m,(min 1 ((S:ℝ)/(distance m h)))^3 *
      (Real.sqrt ((distance m h).gcd c:ℝ)*‖wave T (fun t => (w t:ℂ)) u (h:ZMod r)‖)) ≤
      10*(Real.sqrt (2*(c.divisors.card:ℝ)*(∑ t ∈ T,‖(w t:ℂ)‖^2))*S) := by
  let f := fun h : ℕ => (min 1 ((S:ℝ)/h))^3 *
    (Real.sqrt (h.gcd c:ℝ)*‖wave T (fun t => (w t:ℂ)) u (h:ZMod r)‖)
  have hf (h : ℕ) : 0 ≤ f h := by dsimp [f]; positivity
  have hbase : (∑ h ∈ Ico 1 m,f h) ≤
      5*(Real.sqrt (2*(c.divisors.card:ℝ)*(∑ t ∈ T,‖(w t:ℂ)‖^2))*S) := by
    apply (sum_le_sum_of_subset_of_nonneg (show Ico 1 m ⊆ Icc 1 m from fun h hh =>
      mem_Icc.mpr ⟨(mem_Ico.mp hh).1,(mem_Ico.mp hh).2.le⟩) (fun h _ _ => hf h)).trans
    exact B33SmoothedFrequency.smoothed_gcd_wave hrS hc T _ u hw
  calc
    _ = ∑ h ∈ Ico 1 m,f (distance m h) := by
      apply sum_congr rfl
      intro h hh
      dsimp only [f]
      rw [← wave_norm_distance hrm (mem_Ico.mp hh).2.le T w u]
    _ ≤ 2*(∑ h ∈ Ico 1 m,f h) := folded_sum_le m f hf
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbase (by norm_num)).trans_eq (by ring)

theorem completed_wave_norm {r m c S : ℕ} [NeZero r] (hrm : r ∣ m) (hc : 0 < c)
    (hrS : r ≤ S) (T : Finset ℕ) (hw : ∀ t ∈ T,t < r) (w : ℕ → ℝ) (u : (ZMod r)ˣ)
    (F : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ h ∈ Ico 1 m,
      ‖F h‖ ≤ B*((min 1 ((S:ℝ)/(distance m h)))^3 * Real.sqrt ((distance m h).gcd c:ℝ))) :
    ‖(m:ℂ)⁻¹ * ∑ h ∈ Ico 1 m,F h*wave T (fun t => (w t:ℂ)) u (h:ZMod r)‖ ≤
      (B/m)*(10*(Real.sqrt (2*(c.divisors.card:ℝ)*(∑ t ∈ T,‖(w t:ℂ)‖^2))*S)) := by
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  calc
    _ ≤ (m:ℝ)⁻¹ * ∑ h ∈ Ico 1 m,B * ((min 1 ((S:ℝ)/(distance m h)))^3 *
      (Real.sqrt ((distance m h).gcd c:ℝ)*‖wave T (fun t => (w t:ℂ)) u (h:ZMod r)‖)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro h hh
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hF h hh) (norm_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,← mul_assoc,mul_comm (m:ℝ)⁻¹ B,← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (folded_wave_bound hrm hc hrS T hw w u) (by positivity)

end
end B33FrequencyFold

end

section

namespace B33NonzeroEnvelope

open Finset ZMod B33NonzeroShift B33TagFrequency B33FrequencyFold B33CoprimeWeil
open scoped Classical
noncomputable section

def representative (m k : ℕ) : ℤ :=
  if k ≤ m-k then (k:ℤ) else (k:ℤ)-(m:ℤ)

theorem representative_abs {m k : ℕ} (hk : k ≤ m) :
    (representative m k).natAbs=distance m k := by
  by_cases ht : k ≤ m-k
  · simp [representative,distance,ht]
  · have he : (k:ℤ)-(m:ℤ) = -((m-k:ℕ):ℤ) := by
      rw [Nat.cast_sub hk]
      ring
    rw [representative,ite_eq_right ht,he,Int.natAbs_neg,Int.natAbs_natCast,
      distance,min_eq_right (by omega)]

theorem cast_representative {m k : ℕ} :
    (representative m k:ZMod m)=(k:ZMod m) := by
  unfold representative
  split_ifs
  · rw [Int.cast_natCast]
  · rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,natCast_self,sub_zero]

theorem rowFactor_center {N : ℤ} {p q d e f g : ℕ} (k₀ : ℤ) (h : ℕ)
    [NeZero (modulus q d e f g)] :
    rowFactor N p q d e f g k₀ (representative (modulus q d e f g) h) =
      rowFactor N p q d e f g k₀ h := by
  unfold rowFactor
  split_ifs
  · simp only [phase,Int.cast_mul,Int.cast_neg,cast_representative,Int.cast_natCast]
  · rfl

def amplitude (q B N P : ℕ) : ℝ :=
  let c := q*B
  (1+(P:ℝ)/c) *
    ((3+2*Real.log c)*(c.divisors.card:ℝ)*Real.sqrt c*Real.sqrt (B.gcd N))

theorem amplitude_nonneg (q B N P : ℕ) : 0 ≤ amplitude q B N P := by
  unfold amplitude
  have := Real.log_natCast_nonneg (q*B)
  positivity

theorem centered_weil_bound {q B N m k P : ℕ} (hqB : 0 < q*B) (hqN : q.Coprime N)
    (hk : k ≤ m) :
    weilBound (q*B) N (representative m k) P ≤ amplitude q B N P *
      Real.sqrt ((distance m k).gcd (q*B):ℝ) := by
  let c := q*B
  let t := distance m k
  have hG : c.gcd N=B.gcd N := by
    dsimp only [c]
    rw [Nat.mul_comm q B,Nat.gcd_mul_left_left_of_gcd_eq_one hqN]
  have hf : c.gcd (t*N) ≤ (c.gcd t)*(B.gcd N) := by
    rw [← hG]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hqB)
      (Nat.gcd_pos_of_pos_left _ hqB)) (gcd_mul_dvd_mul_gcd _ _ _)
  have hg : Real.sqrt (c.gcd (t*N):ℝ) ≤
      Real.sqrt (c.gcd t:ℝ)*Real.sqrt (B.gcd N:ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hf)
  unfold weilBound amplitude
  rw [Int.natAbs_mul,representative_abs hk,Int.natAbs_natCast]
  have := Real.log_natCast_nonneg c
  change (1+(P:ℝ)/c)*((3+2*Real.log c)*(c.divisors.card:ℝ)*Real.sqrt (c.gcd (t*N):ℝ)*
    Real.sqrt c) ≤ ((1+(P:ℝ)/c)*((3+2*Real.log c)*(c.divisors.card:ℝ)*Real.sqrt c*
    Real.sqrt (B.gcd N:ℝ)))*Real.sqrt (t.gcd c:ℝ)
  rw [Nat.gcd_comm t c]
  calc
    _ ≤ (1+(P:ℝ)/c)*((3+2*Real.log c)*(c.divisors.card:ℝ)*
        (Real.sqrt (c.gcd t:ℝ)*Real.sqrt (B.gcd N:ℝ))*Real.sqrt c) := by gcongr
    _ = _ := by ring

theorem cubic_envelope_of_window {m k W : ℕ} {S : ℝ} (hk : 0 < k) (hkm : k < m) (hW : 0 < W)
    (hS : (m:ℝ)/(2*W) ≤ S) :
    (min 1 ((m:ℝ)/(2*min (k:ℝ) ((m:ℝ)-k)*W)))^3 ≤
      (min 1 ((S:ℝ)/(distance m k)))^3 := by
  have he : (distance m k:ℝ)=min (k:ℝ) ((m:ℝ)-k) := by
    unfold distance
    rw [Nat.cast_min,Nat.cast_sub hkm.le]
  have ht : (0:ℝ) < distance m k := by
    exact_mod_cast (lt_min hk (Nat.sub_pos_of_lt hkm))
  have hw : (0:ℝ) < W := by exact_mod_cast hW
  rw [← he]
  apply pow_le_pow_left₀ (by positivity)
  apply min_le_min le_rfl
  simpa only [div_div,show 2*(W:ℝ)*distance m k=2*distance m k*W by ring] using
    div_le_div_of_nonneg_right hS ht.le

theorem centered_base_envelope {N q d e f g V W k A₀ : ℕ} {S : ℝ} {k₀ α β T : ℤ}
    [NeZero (modulus q d e f g)]
    (hN : 0 < N) (hA₀ : 0 < A₀) (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hqN : q.Coprime N) (hqd : q.Coprime d) (hqf : q.Coprime f)
    (hαd : (d:ℤ) ∣ α) (hαf : (f:ℤ) ∣ α+k₀)
    (hβe : (e:ℤ) ∣ β) (hβg : (g:ℤ) ∣ β-k₀)
    (hW : 0 < W) (hk : 0 < k) (hkm : k < modulus q d e f g)
    (hS : (modulus q d e f g:ℝ)/(2*W) ≤ S)
    (P : ℕ) (lo hi : ℕ → ℕ) (hlo : Antitone lo) (hhi : Antitone hi)
    (X : ℝ) (hX : 0 ≤ X)
    (hEnds : ((hi (P-1)-lo (P-1):ℕ):ℝ) +
      (((lo 0:ℝ)-lo (P-1))+((max (lo 0) (hi 0):ℝ)-max (lo (P-1)) (hi (P-1)))) ≤ X) :
    let A := d.lcm f
    let B := e.lcm g
    let D := A.gcd B
    let C := q*(B/D)
    let c := q*B
    let m := modulus q d e f g
    let w := fun j => ∑ a ∈ Ico (lo j) (hi j), stdAddChar ((a:ZMod m)*(k:ZMod m))
    V.Coprime c → (((A/D:ℕ):ℤ)*V+(C:ℤ)*T=1) →
    ‖∑ j ∈ range P,if (A₀+j).Coprime N then
      B33WindowSmoothing.uniform m W (k:ZMod m)^3*w j*rowFactor N (A₀+j) q d e f g k₀ k
      else 0‖ ≤
      ((N.divisors.card:ℝ)*amplitude q B N P*X) *
        ((min 1 ((S:ℝ)/(distance m k)))^3*Real.sqrt ((distance m k).gcd c:ℝ)) := by
  dsimp only
  intro hV hInv
  let m := modulus q d e f g
  let B := e.lcm g
  let c := q*B
  let h := representative m k
  let w := fun j => ∑ a ∈ Ico (lo j) (hi j), stdAddChar ((a:ZMod m)*(k:ZMod m))
  have hc : 0 < c := Nat.mul_pos hq (Nat.pos_of_ne_zero (Nat.lcm_ne_zero he.ne' hg.ne'))
  have hbase := B33BaseFrequency.smoothed_base_bound (h := h) (T := T)
    hN hA₀ hq hd he hf hg hqd hqf hαd hαf hβe hβg hW hk hkm P lo hi hlo hhi hV hInv
  change ‖∑ j ∈ range P,if (A₀+j).Coprime N then
    B33WindowSmoothing.uniform m W (k:ZMod m)^3*w j*
      rowFactor N (A₀+j) q d e f g k₀ (representative (modulus q d e f g) k) else 0‖ ≤ _ at hbase
  simp_rw [rowFactor_center] at hbase
  apply hbase.trans
  let E := (min 1 ((m:ℝ)/(2*min (k:ℝ) ((m:ℝ)-k)*W)))^3
  let E' := (min 1 ((S:ℝ)/(distance m k)))^3
  let R := Real.sqrt ((distance m k).gcd c:ℝ)
  let endCost := ((hi (P-1)-lo (P-1):ℕ):ℝ) +
    (((lo 0:ℝ)-lo (P-1))+((max (lo 0) (hi 0):ℝ)-max (lo (P-1)) (hi (P-1))))
  let C := (N.divisors.card:ℝ)
  change E*(C*weilBound c N h P*endCost) ≤ (C*amplitude q B N P*X)*(E'*R)
  have hE : 0 ≤ E := by
    have hmink : 0 ≤ min (k:ℝ) ((m:ℝ)-k) :=
      le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hkm.le))
    dsimp [E]
    exact pow_nonneg (le_min zero_le_one (div_nonneg (by positivity) (by positivity))) _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hB := amplitude_nonneg q B N P
  have hWB : 0 ≤ weilBound c N h P := by
    have hm := Real.log_natCast_nonneg c
    unfold weilBound
    positivity
  calc
    _ ≤ E*(C*weilBound c N h P*X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEnds (by positivity)) hE
    _ ≤ E*(C*(amplitude q B N P*R)*X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (centered_weil_bound (q := q) (B := B) (N := N) (P := P) hc hqN hkm.le)
        (by positivity)) hX) hE
    _ ≤ E'*(C*(amplitude q B N P*R)*X) :=
      mul_le_mul_of_nonneg_right (cubic_envelope_of_window hk hkm hW hS) (by positivity)
    _ = _ := by ring

end
end B33NonzeroEnvelope

end

section

namespace B33DyadicBase

open Finset ZMod B33NonzeroShift B33NonzeroEnvelope B33ZeroCompatibility B33FrequencyFold
open scoped Classical
noncomputable section

def markers (N q P : ℕ) : Finset ℕ :=
  (Ico P (P+P)).filter (fun p => p.Coprime N ∧ p.Coprime q)

def mass (N q e g P : ℕ) : ℝ :=
  (N.divisors.card:ℝ)*amplitude q (e.lcm g) N P*(3*((N/P:ℕ):ℝ)+3)

theorem mass_nonneg (N q e g P : ℕ) : 0 ≤ mass N q e g P := by
  unfold mass
  have := amplitude_nonneg q (e.lcm g) N P
  positivity

private theorem rowFactor_not_coprime {N p q d e f g : ℕ} {k h : ℤ}
    [NeZero (modulus q d e f g)] (hpN : p.Coprime N) (hpq : ¬p.Coprime q) :
    rowFactor N p q d e f g k h=0 := by
  have hn : ¬compatible N p q d e f g k := by
    rintro ⟨x,hx,_⟩
    let a := p.gcd q
    have hap : a ∣ p := Nat.gcd_dvd_left p q
    have haq : a ∣ q := Nat.gcd_dvd_right p q
    have ha₁ : (a:ℤ) ∣ (p:ℤ)*x.1 := dvd_mul_of_dvd_left (by exact_mod_cast hap) _
    have ha₂ : (a:ℤ) ∣ (q:ℤ)*x.2 := dvd_mul_of_dvd_left (by exact_mod_cast haq) _
    have haN : a ∣ N := by exact_mod_cast hx ▸ dvd_add ha₁ ha₂
    exact hpq (Nat.dvd_one.mp (hpN.gcd_eq_one ▸ Nat.dvd_gcd hap haN))
  simp only [rowFactor,dite_eq_right hn]

private theorem cancel_integer {d p : ℕ} {k : ℤ}
    (hpd : p.Coprime d) (h : (d:ℤ) ∣ (p:ℤ)*k) : (d:ℤ) ∣ k := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at h
  exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using
    (hpd.symm.dvd_mul_left.mp h))

private theorem base_congruences {N p q d e f g : ℕ} {k : ℤ}
    (hpN : p.Coprime N) (hqd : q.Coprime d) (hx : compatible N p q d e f g k) :
    ((d.gcd f:ℕ):ℤ) ∣ k ∧ ((e.gcd g:ℕ):ℤ) ∣ k := by
  obtain ⟨x,hline,ht⟩ := hx
  have hpe : p.Coprime e := B33TaggedRowTransform.marker_coprime (k := 0)
    (by simpa only [Int.natAbs_natCast] using hpN) hline (by simpa using ht.2.1)
  let r := d.gcd f
  let s := e.gcd g
  have hr : q.Coprime r := hqd.coprime_dvd_right (Nat.gcd_dvd_left d f)
  have hs : p.Coprime s := hpe.coprime_dvd_right (Nat.gcd_dvd_left e g)
  have hd : (r:ℤ) ∣ x.1 := (by exact_mod_cast Nat.gcd_dvd_left d f : (r:ℤ) ∣ (d:ℤ)).trans ht.1
  have hf : (r:ℤ) ∣ x.1+q*k :=
    (by exact_mod_cast Nat.gcd_dvd_right d f : (r:ℤ) ∣ (f:ℤ)).trans ht.2.2.1
  have he : (s:ℤ) ∣ x.2 :=
    (by exact_mod_cast Nat.gcd_dvd_left e g : (s:ℤ) ∣ (e:ℤ)).trans ht.2.1
  have hg : (s:ℤ) ∣ x.2-p*k :=
    (by exact_mod_cast Nat.gcd_dvd_right e g : (s:ℤ) ∣ (g:ℤ)).trans ht.2.2.2
  exact ⟨cancel_integer hr (by simpa only [add_sub_cancel_left] using dvd_sub hf hd),
    cancel_integer hs (by simpa only [sub_sub_cancel] using dvd_sub he hg)⟩

private theorem endCost {N q lo hi P L : ℕ} (hP : 0 < P) (hlo : lo ≤ N/P) :
    let a := fun j => B33MovingRow.lower N q lo hi (P+j)
    let b := fun j => B33MovingRow.upper N q lo hi (P+j)
    ((b L-a L:ℕ):ℝ) +
      (((a 0:ℝ)-a L)+((max (a 0) (b 0):ℝ)-max (a L) (b L))) ≤ 3*((N/P:ℕ):ℝ)+3 := by
  dsimp only
  let a := fun j => B33MovingRow.lower N q lo hi (P+j)
  let b := fun j => B33MovingRow.upper N q lo hi (P+j)
  let X := N/P+1
  have h₁ : a 0 ≤ X := by
    simp only [a,B33MovingRow.lower,Nat.add_zero,X,max_le_iff]
    exact ⟨Nat.add_le_add_right hlo _,Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _⟩
  have h₂ : b 0 ≤ X := by
    simp only [b,B33MovingRow.upper,Nat.add_zero,X]
    exact (min_le_right _ _).trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) _)
  have h₃ : b L-a L ≤ X :=
    (Nat.sub_le _ _).trans ((B33MovingRow.upper_antitone N q lo hi P hP (Nat.zero_le L)).trans h₂)
  have h₁' : (a 0:ℝ) ≤ X := by exact_mod_cast h₁
  have h₂' : (max (a 0) (b 0):ℝ) ≤ X := by exact_mod_cast max_le h₁ h₂
  have h₃' : ((b L-a L:ℕ):ℝ) ≤ X := by exact_mod_cast h₃
  have ha : 0 ≤ (a L:ℝ) := by positivity
  have hab : 0 ≤ (max (a L) (b L):ℝ) := by positivity
  change ((b L-a L:ℕ):ℝ) + (((a 0:ℝ)-a L)+((max (a 0) (b 0):ℝ)-max (a L) (b L))) ≤ _
  calc
    _ ≤ 3*(X:ℝ) := by linarith
    _ = _ := by simp only [X,Nat.cast_add,Nat.cast_one]; ring

private theorem coefficient_box (N lo hi p q d e f g W h : ℕ) [NeZero (modulus q d e f g)] :
    let m := modulus q d e f g
    windowCoefficient (m := m) (B33ZeroWindow.rowBox N lo hi (p,q)) W 3 h =
      B33WindowSmoothing.uniform m W (h:ZMod m)^3 *
        ∑ a ∈ Ico (B33MovingRow.lower N q lo hi p) (B33MovingRow.upper N q lo hi p),
          stdAddChar ((a:ZMod m)*(h:ZMod m)) := by
  dsimp only [windowCoefficient,B33FiniteWindow.transform,B33ZeroWindow.rowBox]
  rw [sum_image (fun _ _ _ _ hab => Int.ofNat_inj.mp hab), mul_comm]
  simp only [Int.cast_natCast,one_mul]

theorem base_envelope {N q d e f g lo hi P W h k₀ : ℕ} {S : ℝ}
    [NeZero (modulus q d e f g)]
    (hN : 0 < N) (hP : 0 < P) (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hqN : q.Coprime N) (hqd : q.Coprime d) (hqf : q.Coprime f) (hlo : lo ≤ N/P)
    (hW : 0 < W) (hh : 0 < h) (hhm : h < modulus q d e f g)
    (hS : (modulus q d e f g:ℝ)/(2*W) ≤ S) :
    let m := modulus q d e f g
    let c := q*(e.lcm g)
    ‖∑ p ∈ markers N q P,windowCoefficient (m := m) (B33ZeroWindow.rowBox N lo hi (p,q)) W 3 h *
      rowFactor N p q d e f g k₀ h‖ ≤
        mass N q e g P*((min 1 ((S:ℝ)/(distance m h)))^3*Real.sqrt ((distance m h).gcd c:ℝ)) := by
  dsimp only
  let m := modulus q d e f g
  let A := d.lcm f
  let B := e.lcm g
  let D := A.gcd B
  let C := q*(B/D)
  let c := q*B
  let F := fun p : ℕ => windowCoefficient (m := m) (B33ZeroWindow.rowBox N lo hi (p,q)) W 3 h *
    rowFactor N p q d e f g k₀ h
  by_cases hx : ∃ p ∈ markers N q P, compatible N p q d e f g (k₀:ℤ)
  · obtain ⟨p,hpm,hphit⟩ := hx
    have hpN := (mem_filter.mp hpm).2.1
    obtain ⟨hdf,heg⟩ := base_congruences hpN hqd hphit
    obtain ⟨α,β,hαd,hαf,hβe,hβg⟩ := B33TagFrequency.tag_bases hdf heg
    have hqA : q.Coprime A := (hqd.mul_right hqf).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
    have hA : 0 < A := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' hf.ne')
    obtain ⟨_,hC,_,hAC⟩ := B33TagModuli.row_moduli (B := B) hA hqA
    let _ : NeZero c := ⟨Nat.mul_ne_zero hq.ne' (Nat.lcm_ne_zero he.ne' hg.ne')⟩
    have hCc : C ∣ c := ⟨D,hC.trans (Nat.mul_comm D C)⟩
    obtain ⟨V,hV,T,hInv⟩ := B33TagModuli.lifted_inverse hCc hAC
    have heq : (∑ p ∈ markers N q P,F p) = ∑ p ∈ Ico P (P+P),
        if p.Coprime N then F p else 0 := by
      rw [markers,sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Coprime N
      · by_cases hpq : p.Coprime q
        · rw [ite_eq_left ⟨hp,hpq⟩,ite_eq_left hp]
        · simp [hpq,F,rowFactor_not_coprime hp hpq]
      · simp [hp]
    change ‖∑ p ∈ markers N q P,F p‖ ≤ _
    rw [heq,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    simp_rw [F,coefficient_box]
    let X : ℝ := 3*((N/P:ℕ):ℝ)+3
    have hb := centered_base_envelope (k₀ := (k₀:ℤ)) (V := V) (T := T)
      hN hP hq hd he hf hg hqN hqd hqf hαd hαf hβe hβg hW hh hhm hS P
      (fun j => B33MovingRow.lower N q lo hi (P+j)) (fun j => B33MovingRow.upper N q lo hi (P+j))
      (B33MovingRow.lower_antitone N q lo hi P hP) (B33MovingRow.upper_antitone N q lo hi P hP)
      X (by dsimp [X]; positivity) (endCost hP hlo) hV hInv
    exact hb
  · have hz : (∑ p ∈ markers N q P,F p)=0 := by
      apply sum_eq_zero
      intro p hp
      have hn : ¬compatible N p q d e f g (k₀:ℤ) := fun ht => hx ⟨p,hp,ht⟩
      simp only [F,rowFactor,dite_eq_right hn,mul_zero]
    change ‖∑ p ∈ markers N q P,F p‖ ≤ _
    rw [hz,norm_zero]
    have := mass_nonneg N q e g P
    have : 0 ≤ S := (by positivity : 0 ≤ (modulus q d e f g:ℝ)/(2*W)).trans hS
    positivity

end
end B33DyadicBase

end

section

namespace B33SmoothingScale

open Finset B33FrequencyFold
noncomputable section

theorem real_smoothed_gcd {H B : ℕ} (hB : 0 < B) (X : ℝ) (hX : 0 ≤ X) :
    (∑ h ∈ Icc 1 H,(min 1 (X/h))^3*Real.sqrt (h.gcd B:ℝ)) ≤
      10*((B.divisors.card:ℝ)*X) := by
  let D := (B.divisors.card:ℝ)
  have hD : 0 ≤ D := by positivity
  by_cases hx : X ≤ 1
  · have hfactor :
        (∑ h ∈ Icc 1 H,(min 1 (X/h))^3*Real.sqrt (h.gcd B:ℝ)) =
          X^3*∑ h ∈ Icc 1 H,(min 1 ((1:ℝ)/h))^3*Real.sqrt (h.gcd B:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro h hh
      have h₁ : (1:ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hh).1
      have hh₀ : (0:ℝ) < h := by linarith
      rw [min_eq_right ((div_le_one hh₀).mpr (hx.trans h₁)),
        min_eq_right ((div_le_one hh₀).mpr h₁)]
      ring
    rw [hfactor]
    have hsum := B33SmoothedFrequency.smoothed_gcd (S := 1) (H := H) (by omega) hB
    have hpow : X^3 ≤ X := by
      calc
        X^3 = X*(X*X) := by ring
        _ ≤ X*1 := mul_le_mul_of_nonneg_left
          ((mul_le_mul hx hx hX zero_le_one).trans_eq (by norm_num)) hX
        _ = X := mul_one _
    calc
      _ ≤ X^3*(5*D) := mul_le_mul_of_nonneg_left (by simpa [D] using hsum) (by positivity)
      _ ≤ X*(5*D) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ _ := by
        have hp := mul_nonneg hD hX
        nlinarith only [hp]
  · let S := ⌈X⌉₊
    have hXS : X ≤ (S:ℝ) := Nat.le_ceil X
    have hS : 0 < S := Nat.ceil_pos.mpr (by linarith)
    have hSX : (S:ℝ) ≤ 2*X := by
      have hl := Nat.ceil_lt_add_one (a := X) hX
      change (S:ℝ) < X+1 at hl
      linarith
    calc
      _ ≤ ∑ h ∈ Icc 1 H,(min 1 ((S:ℝ)/h))^3*Real.sqrt (h.gcd B:ℝ) := by
        apply sum_le_sum
        intro h _
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        apply pow_le_pow_left₀ (by positivity)
        exact min_le_min le_rfl (div_le_div_of_nonneg_right hXS (by positivity))
      _ ≤ 5*(D*S) := B33SmoothedFrequency.smoothed_gcd hS hB
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSX hD)
        (by norm_num)).trans_eq (by ring)

theorem folded_real_smoothed_gcd {m B : ℕ} (hB : 0 < B) (X : ℝ) (hX : 0 ≤ X) :
    (∑ h ∈ Ico 1 m,(min 1 (X/(distance m h)))^3*Real.sqrt ((distance m h).gcd B:ℝ)) ≤
      20*((B.divisors.card:ℝ)*X) := by
  let f := fun h : ℕ => (min 1 (X/h))^3*Real.sqrt (h.gcd B:ℝ)
  have hf (h) : 0 ≤ f h := by dsimp only [f]; positivity
  have hsubset : Ico 1 m ⊆ Icc 1 m := fun h hh =>
    mem_Icc.mpr ⟨(mem_Ico.mp hh).1,(mem_Ico.mp hh).2.le⟩
  apply (folded_sum_le m f hf).trans
  exact (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsubset (fun h _ _ => hf h)).trans
    (real_smoothed_gcd (H := m) hB X hX)) (by norm_num)).trans_eq (by ring)

end
end B33SmoothingScale

end

section

namespace B33NonzeroDyadic

open Finset ZMod B33NonzeroShift B33NonzeroClasses B33ZeroCompatibility
open B33DyadicBase B33FrequencyFold B33ShortFrequency
open scoped Classical
noncomputable section

theorem frequencyPeriod_dvd (q d e f g : ℕ) (hd : 0 < d) (he : 0 < e) :
    frequencyPeriod d e f g ∣ modulus q d e f g := by
  let m₀ := d.lcm e
  let m₁ := f.lcm g
  let c₀ := m₀.gcd m₁
  let r := m₁/c₀
  let C := shiftPeriod d e f g
  obtain ⟨_,_,hr,_⟩ := B33TagModuli.shift_moduli (m₁ := m₁)
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne'))
  have hm : d.lcm (labels e f g)=m₀*r := by
    rw [hr]
    exact (Nat.lcm_assoc d e (f.lcm g)).symm
  change r/(r.gcd (C/c₀)) ∣ q*(d.lcm (labels e f g))
  rw [hm]
  exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans
    ((dvd_mul_left r m₀).trans (dvd_mul_left (m₀*r) q))

def classSum (N q d e f g lo hi P W J k₀ : ℕ) : ℂ :=
  let C := shiftPeriod d e f g
  ∑ p ∈ markers N q P,∑ t ∈ shiftClass J C k₀,triangleWeight J C k₀ t*
    B33ZeroAssembly.nonzeroFrequencies N p q d e f g ((k₀:ℤ)+(C:ℤ)*t)
      (B33ZeroWindow.rowBox N lo hi (p,q)) W 3

def tagWindow (N q d e f g lo hi P W J : ℕ) : ℂ :=
  ∑ p ∈ markers N q P,∑ k ∈ Ico 1 J,((J-k:ℕ):ℂ)*
    B33ZeroAssembly.nonzeroFrequencies N p q d e f g (k:ℤ)
      (B33ZeroWindow.rowBox N lo hi (p,q)) W 3

theorem tagWindow_split {N q d e f g lo hi P W J : ℕ}
    (hC : 0 < shiftPeriod d e f g) :
    tagWindow N q d e f g lo hi P W J =
      ∑ k₀ ∈ range (shiftPeriod d e f g),classSum N q d e f g lo hi P W J k₀ := by
  unfold tagWindow
  let C := shiftPeriod d e f g
  calc
    _ = ∑ p ∈ markers N q P,∑ k₀ ∈ range C,∑ t ∈ shiftClass J C k₀,
        triangleWeight J C k₀ t * B33ZeroAssembly.nonzeroFrequencies N p q d e f g
          ((k₀:ℤ)+(C:ℤ)*t) (B33ZeroWindow.rowBox N lo hi (p,q)) W 3 := by
      apply sum_congr rfl
      intro p _
      simpa only [triangleWeight,Nat.cast_add,Nat.cast_mul] using
        split_by_period J C hC (fun k => ((J-k:ℕ):ℂ)*
          B33ZeroAssembly.nonzeroFrequencies N p q d e f g (k:ℤ)
            (B33ZeroWindow.rowBox N lo hi (p,q)) W 3)
    _ = _ := sum_comm

private theorem class_representation {N q d e f g lo hi P W J k₀ : ℕ}
    [NeZero (modulus q d e f g)] [NeZero (frequencyPeriod d e f g)]
    (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hqd : q.Coprime d) (hqf : q.Coprime f) :
    let m := modulus q d e f g
    let r := frequencyPeriod d e f g
    let C := shiftPeriod d e f g
    let F := fun h => ∑ p ∈ markers N q P,
      windowCoefficient (m := m) (B33ZeroWindow.rowBox N lo hi (p,q)) W 3 h * rowFactor N p q d e f g k₀ h
    ∃ v : (ZMod r)ˣ, classSum N q d e f g lo hi P W J k₀ =
      (m:ℂ)⁻¹*∑ h ∈ Ico 1 m,
        F h*wave (shiftClass J C k₀) (triangleWeight J C k₀) v h := by
  have hp (p : ℕ) (hp : p ∈ markers N q P) : p.Coprime q ∧ p.Coprime (N:ℤ).natAbs := by
    rcases (mem_filter.mp hp).2 with ⟨hpN,hpq⟩
    exact ⟨hpq,by simpa only [Int.natAbs_natCast] using hpN⟩
  exact completed_class_identity (N := (N:ℤ)) hd he hf hg hq hqd hqf J k₀ (markers N q P) hp
    (fun p => B33ZeroWindow.rowBox N lo hi (p,q)) W 3

def goodClassCost (q d e f g N P J S : ℕ) : ℝ :=
  let m := modulus q d e f g
  let c := q*(e.lcm g)
  let C := shiftPeriod d e f g
  (mass N q e g P/m)*(10*(Real.sqrt (2*(c.divisors.card:ℝ)*(((J/C+1:ℕ):ℝ)*(J:ℝ)^2))*S))

theorem good_class_bound {N q d e f g lo hi P W J k₀ S : ℕ}
    (hN : 0 < N) (hP : 0 < P) (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hqN : q.Coprime N) (hqd : q.Coprime d) (hqf : q.Coprime f) (hlo : lo ≤ N/P)
    (hW : 0 < W) (hS : (modulus q d e f g:ℝ)/(2*W) ≤ S)
    (hrS : frequencyPeriod d e f g ≤ S)
    (hgood : J/shiftPeriod d e f g+1 ≤ frequencyPeriod d e f g) :
    ‖classSum N q d e f g lo hi P W J k₀‖ ≤ goodClassCost q d e f g N P J S := by
  let m := modulus q d e f g
  let c := q*(e.lcm g)
  let r := frequencyPeriod d e f g
  let C := shiftPeriod d e f g
  let L := shiftClass J C k₀
  have hM : 0 < m := Nat.mul_pos hq (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne'
    (labels_pos he hf hg).ne'))
  have hc : 0 < c := Nat.mul_pos hq (Nat.pos_of_ne_zero (Nat.lcm_ne_zero he.ne' hg.ne'))
  let _ : NeZero m := ⟨hM.ne'⟩
  let _ : NeZero r := ⟨(frequencyPeriod_pos (d := d) (e := e) hf hg).ne'⟩
  have hL (t) (ht : t ∈ L) : t < r := (mem_range.mp (mem_filter.mp ht).1).trans_le hgood
  let w : ℕ → ℝ := fun t => ((J-(k₀+C*t):ℕ):ℝ)
  let F := fun h => ∑ p ∈ markers N q P,
    windowCoefficient (m := m) (B33ZeroWindow.rowBox N lo hi (p,q)) W 3 h * rowFactor N p q d e f g k₀ h
  have hF (h) (hh : h ∈ Ico 1 m) :
      ‖F h‖ ≤ mass N q e g P *
        ((min 1 ((S:ℝ)/(distance m h)))^3 * Real.sqrt ((distance m h).gcd c:ℝ)) :=
    base_envelope hN hP hq hd he hf hg hqN hqd hqf hlo hW (mem_Ico.mp hh).1 (mem_Ico.mp hh).2 hS
  obtain ⟨v, hv⟩ := class_representation (N := N) (lo := lo) (hi := hi) (P := P)
    (W := W) (J := J) (k₀ := k₀) hq hd he hf hg hqd hqf
  rw [hv]
  have hb := completed_wave_norm (S := S) (c := c) (frequencyPeriod_dvd q d e f g hd he)
    hc hrS L hL w v F (mass N q e g P) (mass_nonneg N q e g P) hF
  simp only [w,Complex.ofReal_natCast] at hb
  apply hb.trans
  change (mass N q e g P/m)*(10*(Real.sqrt (2*(c.divisors.card:ℝ)*
    (∑ t ∈ L,‖triangleWeight J C k₀ t‖^2))*S)) ≤
    (mass N q e g P/m)*(10*(Real.sqrt (2*(c.divisors.card:ℝ)*(((J/C+1:ℕ):ℝ)*(J:ℝ)^2))*S))
  have := mass_nonneg N q e g P
  gcongr
  exact class_energy J C k₀

theorem good_window_bound {N q d e f g lo hi P W J S : ℕ}
    (hN : 0 < N) (hP : 0 < P) (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hqN : q.Coprime N) (hqd : q.Coprime d) (hqf : q.Coprime f) (hlo : lo ≤ N/P)
    (hW : 0 < W) (hS : (modulus q d e f g:ℝ)/(2*W) ≤ S)
    (hrS : frequencyPeriod d e f g ≤ S)
    (hgood : J/shiftPeriod d e f g+1 ≤ frequencyPeriod d e f g) :
    ‖tagWindow N q d e f g lo hi P W J‖ ≤
      (shiftPeriod d e f g:ℝ)*goodClassCost q d e f g N P J S := by
  rw [tagWindow_split (shiftPeriod_pos hd he hf)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k₀ ∈ range (shiftPeriod d e f g),goodClassCost q d e f g N P J S :=
      sum_le_sum (fun _ _ => good_class_bound hN hP hq hd he hf hg hqN hqd hqf hlo hW hS hrS hgood)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

def scaledGoodCost (q d e f g N P J W : ℕ) : ℝ :=
  let c := q*(e.lcm g)
  let C := shiftPeriod d e f g
  (10*(mass N q e g P)*C/W) *
    Real.sqrt (2*(c.divisors.card:ℝ)*(((J/C+1:ℕ):ℝ)*(J:ℝ)^2))

theorem good_window_at_scale {N q d e f g lo hi P W J : ℕ}
    (hN : 0 < N) (hP : 0 < P) (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hqN : q.Coprime N) (hqd : q.Coprime d) (hqf : q.Coprime f) (hlo : lo ≤ N/P)
    (hW : 0 < W) (hrX : (frequencyPeriod d e f g:ℝ) ≤ (modulus q d e f g:ℝ)/(2*W))
    (hgood : J/shiftPeriod d e f g+1 ≤ frequencyPeriod d e f g) :
    ‖tagWindow N q d e f g lo hi P W J‖ ≤ scaledGoodCost q d e f g N P J W := by
  let m := modulus q d e f g
  let c := q*(e.lcm g)
  let C := shiftPeriod d e f g
  let X := (m:ℝ)/(2*W)
  let S := ⌈X⌉₊
  have hM : 0 < m := Nat.mul_pos hq (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne'
    (labels_pos he hf hg).ne'))
  have hMr : (0:ℝ) < m := by exact_mod_cast hM
  have hWr : (0:ℝ) < W := by exact_mod_cast hW
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hXS : X ≤ (S:ℝ) := Nat.le_ceil X
  have hrS : frequencyPeriod d e f g ≤ S := by exact_mod_cast hrX.trans hXS
  have hX₁ : 1 ≤ X := (by exact_mod_cast frequencyPeriod_pos (d := d) (e := e) hf hg :
    (1:ℝ) ≤ (frequencyPeriod d e f g:ℝ)).trans hrX
  have hSX : (S:ℝ) ≤ 2*X := by
    have ht := Nat.ceil_lt_add_one (a := X) hX
    change (S:ℝ) < X+1 at ht
    linarith
  have := mass_nonneg N q e g P
  let Y := Real.sqrt (2*(c.divisors.card:ℝ)*(((J/C+1:ℕ):ℝ)*(J:ℝ)^2))
  calc
    _ ≤ (C:ℝ)*goodClassCost q d e f g N P J S :=
      good_window_bound hN hP hq hd he hf hg hqN hqd hqf hlo hW hXS hrS hgood
    _ ≤ (C:ℝ)*((mass N q e g P/m)*(10*(Y*(2*X)))) := by
      change (C:ℝ)*((mass N q e g P/m)*(10*(Y*S))) ≤ _
      gcongr
    _ = _ := by
      change (C:ℝ)*((mass N q e g P/m)*(10*(Y*(2*((m:ℝ)/(2*W)))))) =
        (10*(mass N q e g P)*C/W)*Y
      field_simp

def crudeBaseCost (N q e g P W : ℕ) : ℝ :=
  10*(mass N q e g P)*((q*(e.lcm g)).divisors.card:ℝ)/W

theorem crude_base_bound {N q d e f g lo hi P W k₀ : ℕ}
    (hN : 0 < N) (hP : 0 < P) (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hqN : q.Coprime N) (hqd : q.Coprime d) (hqf : q.Coprime f) (hlo : lo ≤ N/P)
    (hW : 0 < W) :
    ‖∑ p ∈ markers N q P,B33ZeroAssembly.nonzeroFrequencies N p q d e f g k₀
        (B33ZeroWindow.rowBox N lo hi (p,q)) W 3‖ ≤ crudeBaseCost N q e g P W := by
  let m := modulus q d e f g
  let c := q*(e.lcm g)
  let X := (m:ℝ)/(2*W)
  let M := mass N q e g P
  have hM : 0 < m := Nat.mul_pos hq (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne'
    (labels_pos he hf hg).ne'))
  have hc : 0 < c := Nat.mul_pos hq (Nat.pos_of_ne_zero (Nat.lcm_ne_zero he.ne' hg.ne'))
  have hMr : (0:ℝ) < m := by exact_mod_cast hM
  have hWr : (0:ℝ) < W := by exact_mod_cast hW
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hmass : 0 ≤ M := mass_nonneg N q e g P
  let _ : NeZero m := ⟨hM.ne'⟩
  let F := fun h => ∑ p ∈ markers N q P,
    windowCoefficient (m := m) (B33ZeroWindow.rowBox N lo hi (p,q)) W 3 h * rowFactor N p q d e f g k₀ h
  have hF (h) (hh : h ∈ Ico 1 m) :
      ‖F h‖ ≤ M*((min 1 (X/(distance m h)))^3*Real.sqrt ((distance m h).gcd c:ℝ)) :=
    base_envelope hN hP hq hd he hf hg hqN hqd hqf hlo hW (mem_Ico.mp hh).1 (mem_Ico.mp hh).2 le_rfl
  simp_rw [nonzeroFrequencies_eq_nat]
  rw [← mul_sum,sum_comm]
  change ‖(m:ℂ)⁻¹*∑ h ∈ Ico 1 m,F h‖ ≤ _
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  calc
    _ ≤ (m:ℝ)⁻¹*∑ h ∈ Ico 1 m,
          M*((min 1 (X/(distance m h)))^3*Real.sqrt ((distance m h).gcd c:ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hF) (by positivity)
    _ ≤ (m:ℝ)⁻¹*(M*(20*((c.divisors.card:ℝ)*X))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (B33SmoothingScale.folded_real_smoothed_gcd hc X hX) hmass) (by positivity)
    _ = _ := by
      change (m:ℝ)⁻¹*(M*(20*((c.divisors.card:ℝ)*((m:ℝ)/(2*W))))) =
        10*M*(c.divisors.card:ℝ)/W
      field_simp
      ring

theorem crude_window_bound {N q d e f g lo hi P W J : ℕ}
    (hN : 0 < N) (hP : 0 < P) (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hqN : q.Coprime N) (hqd : q.Coprime d) (hqf : q.Coprime f) (hlo : lo ≤ N/P)
    (hW : 0 < W) :
    ‖tagWindow N q d e f g lo hi P W J‖ ≤ (J:ℝ)^2*crudeBaseCost N q e g P W := by
  unfold tagWindow
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (norm_sum_le _ _).trans
  let B := crudeBaseCost N q e g P W
  have hn : 0 ≤ B := by
    dsimp [B,crudeBaseCost]
    have := mass_nonneg N q e g P
    positivity
  calc
    _ ≤ ∑ _k ∈ Ico 1 J,(J:ℝ)*B := by
      apply sum_le_sum
      intro k _
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast Nat.sub_le J k)
        (crude_base_bound hN hP hq hd he hf hg hqN hqd hqf hlo hW) (norm_nonneg _) (by positivity)
    _ = ((Ico 1 J).card:ℝ)*((J:ℝ)*B) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hcard : ((Ico 1 J).card:ℝ) ≤ J := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le J 1
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

end
end B33NonzeroDyadic

end
