import Mathlib
open Finset
private def Pairs (d : ℕ) := d.divisorsAntidiagonal.filter (fun z => z.1 < z.2)
private theorem pairCount (d : ℕ) (hd : 3 ≤ d) (hs : Squarefree d) (h4 : d % 4=3) :
    (Pairs d).card = 2^(d.primeFactors.card-1) := by
  have hn : d ≠ 0 := by omega
  have hne (z : ℕ×ℕ) (hz : z ∈ d.divisorsAntidiagonal) : z.1 ≠ z.2 := by
    intro he
    have hh := (Nat.mem_divisorsAntidiagonal.mp hz).1
    revert h4
    rw [← hh,he,Nat.mul_mod]
    have hh4 := Nat.mod_lt z.2 (by decide : 0 < 4)
    interval_cases z.2 % 4 <;> decide
  let other := d.divisorsAntidiagonal.filter (fun z => ¬ z.1 < z.2)
  have flip : (Pairs d).card = other.card := by
    apply card_bij (fun z _ => z.swap)
    · intro z hz
      obtain ⟨h,hlt⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr h,not_lt.mpr hlt.le⟩
    · intro x hx y hy h;exact Prod.swap_injective h
    · intro z hz
      obtain ⟨h,hge⟩ := mem_filter.mp hz
      exact ⟨z.swap,mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr h,by
        change z.2 < z.1;have := hne z h;omega⟩,rfl⟩
  have hcnt : d.divisorsAntidiagonal.card=d.divisors.card := by
    rw [← Nat.map_div_right_divisors, card_map]
  have hprod : d.divisors.card = 2^d.primeFactors.card := by
    rw [Nat.card_divisors hn]
    convert Finset.prod_const (s := d.primeFactors) 2 using 1
    apply prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  have hsum := d.divisorsAntidiagonal.card_filter_add_card_filter_not (fun z => z.1 < z.2)
  change (Pairs d).card + other.card = _ at hsum
  rw [← flip,hcnt,hprod] at hsum
  have hpos : 0 < d.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hstep : d.primeFactors.card = d.primeFactors.card-1+1 := by omega
  conv_rhs at hsum => rw [hstep,pow_succ]
  omega

private def enc (u v : ℤ) : ℤ × ℤ × ℤ :=
  if 3*u ≤ v then (u,u,(u+v)/4) else ((u+v)/4,(v-u)/2,(u+v)/4)
private def dec (z : ℤ × ℤ × ℤ) : ℤ × ℤ :=
  if z.2.1 = z.1 then (z.1,4*z.2.2-z.1) else (2*z.1-z.2.1,2*z.1+z.2.1)
private theorem mods (u v : ℤ) (h : (u*v) % 4=3) : (u+v) % 4=0 ∧ (v-u) % 2=0 := by
  rw [Int.mul_emod] at h
  have hu := Int.emod_nonneg u (by decide : (4:ℤ) ≠ 0)
  have hv := Int.emod_nonneg v (by decide : (4:ℤ) ≠ 0)
  have hu' := Int.emod_lt_of_pos u (by decide : (0:ℤ)<4)
  have hv' := Int.emod_lt_of_pos v (by decide : (0:ℤ)<4)
  interval_cases x : u % 4 <;> interval_cases y : v % 4 <;> simp_all <;> omega
private theorem prim (d : ℕ) (hs : Squarefree d) (a b c : ℤ)
    (h : b^2-4*a*c = -(d:ℤ)) : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs=1 := by
  let g := Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs
  have h1 := Nat.gcd_dvd_left (Nat.gcd a.natAbs b.natAbs) c.natAbs
  have ha : (g:ℤ) ∣ a := Int.natCast_dvd.mpr (dvd_trans h1 (Nat.gcd_dvd_left ..))
  have hb : (g:ℤ) ∣ b := Int.natCast_dvd.mpr (dvd_trans h1 (Nat.gcd_dvd_right ..))
  have hc : (g:ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  have hh : (g:ℤ)*(g:ℤ) ∣ (d:ℤ) := ⟨4*i*k-j^2,by rw [hi,hj,hk] at h; linear_combination h⟩
  have ht : g*g ∣ d := by exact_mod_cast hh
  exact Nat.isUnit_iff.mp (hs g ht)
private def Valid (d : ℕ) (z : ℤ × ℤ × ℤ) : Prop :=
  let a := z.1; let b := z.2.1; let c := z.2.2
  ((1 ≤ a ∧ a ≤ d) ∧ (- (d:ℤ) ≤ b ∧ b ≤ d) ∧ (1 ≤ c ∧ c ≤ d)) ∧
   b^2-4*a*c = -(d:ℤ) ∧ |b| ≤ a ∧ a ≤ c ∧ ((|b|=a ∨ a=c) → 0 ≤ b) ∧
   Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs=1 ∧ (b=0 ∨ b=a ∨ a=c)
private theorem forward (d : ℕ) (hs : Squarefree d) (h4 : d % 4=3)
    (u v : ℤ) (hu : 1≤u) (hlt : u<v) (hp : u*v=d) :
    Valid d (enc u v) ∧ dec (enc u v) = (u,v) := by
  have hm : (u*v) % 4=3 := by rw [hp];exact_mod_cast h4
  obtain ⟨m,n⟩ := mods u v hm
  have hbound : v ≤ (d:ℤ) := by nlinarith
  let q := (u+v)/4
  let t := (v-u)/2
  have hq : 4*q=u+v := by dsimp [q];omega
  have ht : 2*t=v-u := by dsimp [t];omega
  unfold enc
  split
  · rename_i h
    change Valid d (u,u,q) ∧ dec (u,u,q) = _
    have he : u^2-4*u*q = -(d:ℤ) := by linear_combination -u*hq - hp
    simp only [Valid,dec,abs_of_nonneg (by omega : 0 ≤ u),prim d hs u u q he,he]
    grind
  · rename_i h
    change Valid d (q,t,q) ∧ dec (q,t,q) = _
    have he : t^2-4*q*q = -(d:ℤ) := by
      apply_fun (fun z : ℤ => 4*z) <;> try exact (fun x y h => by dsimp at h; omega)
      linear_combination (norm := ring_nf) (2*t+v-u)*ht - (4*q+u+v)*hq - 4*hp
    have htq : t ≠ q := by omega
    simp only [Valid,dec,if_neg htq,abs_of_nonneg (by omega : 0 ≤ t),prim d hs q t q he,he]
    grind
private theorem backward (d : ℕ) (h4 : d % 4=3) (z : ℤ × ℤ × ℤ) (h : Valid d z) :
    ∃ u v : ℤ, 1≤u ∧ u<v ∧ u*v=d ∧ enc u v=z := by
  obtain ⟨a,b,c⟩ := z
  rcases h with ⟨⟨⟨ha,_⟩,⟨_,_⟩,⟨hc,_⟩⟩,he,hba,hac,hsg,_,hamb⟩
  change b^2-4*a*c = -(d:ℤ) at he
  change |b| ≤ a at hba
  change a ≤ c at hac
  change (|b|=a ∨ a=c) → 0 ≤ b at hsg
  change b=0 ∨ b=a ∨ a=c at hamb
  change 1 ≤ a at ha
  have hm : (d:ℤ) % 4=3 := by exact_mod_cast h4
  have hb : b ≠ 0 := by
    intro e
    subst b
    have eq : (d:ℤ) = 4*(a*c) := by nlinarith
    rw [eq] at hm
    omega
  by_cases e : b=a
  · subst b
    refine ⟨a,4*c-a,ha,by omega,by nlinarith,?_⟩
    simp [enc,show 3*a≤4*c-a by omega]
  · have ec := hamb.resolve_left hb |>.resolve_left e
    subst c
    have hp : 0 ≤ b := hsg (Or.inr rfl)
    rw [abs_of_nonneg hp] at hba
    refine ⟨2*a-b,2*a+b,by omega,by omega,by nlinarith,?_⟩
    simp [enc,show ¬3*(2*a-b)≤2*a+b by omega] <;> omega


theorem Conjectures.Goldbach.Gauss1801GenusTheoryAmbiguousForms : (letI := Classical.propDecidable;
∀ (d : ℕ), 3 ≤ d → Squarefree d → d % 4 = 3 →
  ((((Finset.Icc (1 : ℤ) (d : ℤ) ×ˢ
      (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (1 : ℤ) (d : ℤ))).filter
    (fun t =>
      let a := t.1; let b := t.2.1; let c := t.2.2;
      b ^ 2 - 4 * a * c = -(d : ℤ) ∧
      |b| ≤ a ∧ a ≤ c ∧
      ((|b| = a ∨ a = c) → 0 ≤ b) ∧
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 ∧
      (b = 0 ∨ b = a ∨ a = c))).card) =
  2 ^ (d.primeFactors.card - 1))) := by
  classical
  intro d hd hs h4
  rw [← pairCount d hd hs h4]
  symm
  apply Finset.card_bij (fun z _ => enc (z.1:ℤ) (z.2:ℤ))
  · intro z hz
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hz
    obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hm
    have hu : 1≤z.1 := by
      by_contra! hh
      have hz0 : z.1 = 0 := by omega
      rw [hz0, Nat.zero_mul] at he
      omega
    have f := (forward d hs h4 z.1 z.2 (by exact_mod_cast hu) (by exact_mod_cast hl) (by exact_mod_cast he)).1
    simpa only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,Valid] using f
  · intro x hx y hy he
    have inv (z : ℕ×ℕ) (hz : z ∈ Pairs d) : dec (enc z.1 z.2) = ((z.1:ℤ),(z.2:ℤ)) := by
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hz
      obtain ⟨hp,_⟩ := Nat.mem_divisorsAntidiagonal.mp hm
      have hu : 1 ≤ z.1 := by
        by_contra! hh
        have hz0 : z.1 = 0 := by omega
        rw [hz0, Nat.zero_mul] at hp
        omega
      exact (forward d hs h4 z.1 z.2 (by exact_mod_cast hu) (by exact_mod_cast hl) (by exact_mod_cast hp)).2
    have he' := congrArg dec he
    rw [inv x hx, inv y hy] at he'
    have h1 : (x.1:ℤ)=(y.1:ℤ) := congrArg Prod.fst he'
    have h2 : (x.2:ℤ)=(y.2:ℤ) := congrArg Prod.snd he'
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  · intro z hz
    have h : Valid d z := by simpa only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,Valid] using hz
    obtain ⟨u,v,hu,hl,hp,he⟩ := backward d h4 z h
    have eu : (u.toNat:ℤ)=u := Int.toNat_of_nonneg (by omega)
    have ev : (v.toNat:ℤ)=v := Int.toNat_of_nonneg (by omega)
    refine ⟨(u.toNat,v.toNat),Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,by omega⟩,by change u.toNat<v.toNat;omega⟩,?_⟩
    · change u.toNat*v.toNat=d
      exact_mod_cast (show (u.toNat:ℤ)*(v.toNat:ℤ)=(d:ℤ) by rwa [eu,ev])
    · change enc (u.toNat:ℤ) (v.toNat:ℤ)=z
      rwa [eu,ev]
