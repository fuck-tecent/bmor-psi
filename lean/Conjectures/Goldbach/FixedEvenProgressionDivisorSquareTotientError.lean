import Mathlib
open Finset
open scoped Classical
noncomputable section
namespace Prg7
def cnt (s:Finset ℕ) (l:ℕ) : ℝ := (s.filter fun r=>l∣r).card
lemma interval (b H : ℕ) {l T : ℕ} (ht : 0<T) (hl : l∣T) :
    |cnt (Ioc b (b+H)) l - (H:ℝ)/T * cnt (Icc 1 T) l| ≤ 1 := by
  have hp : 0<l := Nat.pos_of_dvd_of_pos hl ht
  have hl' : 0<(l:ℝ) := by positivity
  have h : ((Ioc b (b+H)).filter fun r => l∣r) =
      ((Ioc 0 (b+H)).filter fun r => l∣r) \ ((Ioc 0 b).filter fun r => l∣r) := by
    ext r; simp only [mem_filter,mem_Ioc,mem_sdiff];omega
  have sub : ((Ioc 0 b).filter fun r => l∣r) ⊆ ((Ioc 0 (b+H)).filter fun r => l∣r) := by
    intro r hr
    obtain ⟨hm,hd⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans (by omega)⟩,hd⟩
  have hi : Icc 1 T = Ioc 0 T := by ext;rw [mem_Icc,mem_Ioc];omega
  unfold cnt
  rw [h,hi,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  simp only [Nat.Ioc_filter_dvd_card_eq_div]
  have hx (x : ℕ) : ((x/l:ℕ):ℝ)*l ≤ x ∧ (x:ℝ)<(((x/l:ℕ):ℝ)+1)*l := by
    constructor
    · exact_mod_cast Nat.div_mul_le_self x l
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (x/l))
  have he : ((T/l:ℕ):ℝ)*l = T := by exact_mod_cast Nat.div_mul_cancel hl
  have hz : (H:ℝ)/T * ((T/l:ℕ):ℝ) * l = H := by
    rw [mul_assoc,he,div_mul_cancel₀ _ (by positivity)]
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_left₀ hl').mp <;> linarith only [(hx b).1,(hx b).2,(hx (b+H)).1,(hx (b+H)).2,hz,Nat.cast_add (R:=ℝ) b H]

def P (M D H l:ℕ) : ℝ := ((range H).filter fun b=>l∣M+b*D).card

lemma count (M D H l:ℕ) (hl:0<l) (hc:l.Coprime D) :
    |P M D H l - (H:ℝ)/l|≤1 := by
  obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder hc M 0
  obtain ⟨k,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hx'
  let s := k+l-1
  have hp : s+1=k+l := by unfold s;omega
  have h (b:ℕ) : l∣M+b*D ↔ l∣s+1+b := by
    rw [hp,show k+l+b=k+b+l by omega,Nat.dvd_add_left (dvd_refl l)]
    have he : D*(k+b) ≡ M+b*D [MOD l] := by
      rw [mul_add,mul_comm D b];exact hx.add_right _
    rw [←Nat.modEq_zero_iff_dvd]
    exact ⟨fun h=>hc.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp (he.trans h)),
      fun h=>he.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _))⟩
  have he : P M D H l=cnt (Ioc s (s+H)) l := by
    unfold P cnt
    congr 1
    apply card_bij (fun b _=>s+1+b)
    · intro b hb
      rw [mem_filter,mem_range] at hb
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),(h b).mp hb.2⟩
    · intro b hb c hc h;omega
    · intro y hy
      rw [mem_filter,mem_Ioc] at hy
      refine ⟨y-(s+1),mem_filter.mpr ⟨mem_range.mpr (by omega),(h _).mpr ?_⟩,by omega⟩
      rw [show s+1+(y-(s+1))=y by omega]
      exact hy.2
  have hs : cnt (Icc 1 l) l=1 := by
    rw [cnt,show Icc 1 l=Ioc 0 l by ext;rw [mem_Icc,mem_Ioc];omega,Nat.Ioc_filter_dvd_card_eq_div,Nat.div_self hl,Nat.cast_one]
  rw [he];simpa only [hs,mul_one] using interval s H hl (dvd_refl l)

lemma main (d e R:ℕ) (hd:0<d) (he:0<e) (hr:d≤R) (a b:ℝ) :
    (∑ g∈Icc 1 R, (g.totient:ℝ)*((if g∣d then a/d else 0)*(if g∣e then b/e else 0))) =
      a*b/(d.lcm e) := by
  have hg := Nat.gcd_pos_of_pos_left e hd
  have hl := Nat.lcm_pos hd he
  have hs : ((Icc 1 R).filter fun g=>g∣d ∧ g∣e) = (d.gcd e).divisors := by
    ext g
    rw [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h=>⟨h.2,hg.ne'⟩,fun h=>⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hd,(Nat.le_of_dvd hd h.1.1).trans hr⟩,h.1⟩⟩
  calc
    _ = ∑ g∈((Icc 1 R).filter fun g=>g∣d ∧ g∣e), (g.totient:ℝ)*(a/d*(b/e)) := by
      rw [sum_filter];refine sum_congr rfl fun g _=>?_
      by_cases h:g∣d <;> by_cases k:g∣e <;> simp [h,k]
    _ = _ := by
      rw [hs,←sum_mul,←Nat.cast_sum,Nat.sum_totient]
      have h : (d.gcd e:ℝ)*d.lcm e=d*(e:ℝ) := by exact_mod_cast Nat.gcd_mul_lcm d e
      field_simp
      linear_combination a*b*h

end Prg7
open Prg7
theorem Conjectures.Goldbach.FixedEvenProgressionDivisorSquareTotientError : (by
  classical
  exact ∀ (M D H R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ),
    0 < D → (∀ d ∈ S, 0 < d ∧ d ≤ R ∧ Nat.Coprime d D) →
    let A := fun b : ℕ => ∑ d ∈ S.filter (fun d => d ∣ M + b*D), w d
    let B := fun g : ℕ => ∑ d ∈ S.filter (fun d => g ∣ d), w d / (d : ℝ)
    |(∑ b ∈ Finset.range H, (A b)^2) -
      (H : ℝ) * (∑ g ∈ Finset.Icc 1 R, (g.totient : ℝ) * (B g)^2)| ≤
        (∑ d ∈ S, |w d|)^2) := by
  classical
  intro M D H R S w _hD hs A B
  have hA : (∑ b∈range H,(A b)^2) =
      ∑ d∈S,∑ e∈S,w d*w e*P M D H (d.lcm e) := by
    unfold A
    simp_rw [sum_filter,sq,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _=>?_
    rw [sum_comm]
    refine sum_congr rfl fun e _=>?_
    calc
      _ = ∑ _b∈((range H).filter fun b=>d.lcm e∣M+b*D),w d*w e := by
        rw [sum_filter];refine sum_congr rfl fun b _=>?_
        by_cases h:d∣M+b*D <;> by_cases k:e∣M+b*D <;> simp [Nat.lcm_dvd_iff,h,k]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm];rfl
  have hB : (∑ g∈Icc 1 R,(g.totient:ℝ)*(B g)^2) =
      ∑ d∈S,∑ e∈S,w d*w e/(d.lcm e) := by
    unfold B
    simp_rw [sum_filter,sq,sum_mul_sum,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d hd=>?_
    rw [sum_comm]
    exact sum_congr rfl fun e he=>Prg7.main d e R (hs d hd).1 (hs e he).1 (hs d hd).2.1 _ _
  rw [hA,hB,mul_sum,←sum_sub_distrib,sq,sum_mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d hd=>?_
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun e he=>?_
  obtain ⟨hd',_,hdc⟩ := hs d hd
  obtain ⟨he',_,hec⟩ := hs e he
  have hc : (d.lcm e).Coprime D := (hdc.mul_left hec).of_dvd_left (Nat.lcm_dvd_mul _ _)
  rw [show (H:ℝ)*(w d*w e/(d.lcm e))=w d*w e*(H/(d.lcm e:ℝ)) by ring,
    ←mul_sub,abs_mul,abs_mul]
  exact mul_le_of_le_one_right (by positivity) (Prg7.count M D H _ (Nat.lcm_pos hd' he') hc)
end
