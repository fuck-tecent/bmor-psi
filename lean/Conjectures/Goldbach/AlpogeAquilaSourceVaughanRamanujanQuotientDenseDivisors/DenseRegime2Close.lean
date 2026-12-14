import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.DenseRegime2CloseAux

open Finset
open scoped Classical

namespace GoldbachDenseDivisors

noncomputable section

namespace RegimeTwo

variable (s : Row)

def box := Icc (s.J+1) s.N ×ˢ Icc (s.J+1) s.N
def levels := (Icc 1 s.N).filter (fun k => s.K < k ∧ k.Coprime (s.a*s.N))
def weight (k : ℕ) := ∑ x ∈ (box s).filter (fun x => prodNat x = k), w_fn x

theorem weight_le {k : ℕ} (hk : k ∈ levels s) :
    |weight s k| ≤ (k.divisors.card : ℝ)*Real.log (k : ℝ) :=
  (abs_sum_le_sum_abs _ _).trans (fixed_r_source_weight (mem_Icc.mp (mem_filter.mp hk).1).1 _
    (fun _ hx => (mem_filter.mp hx).2 ▸ dvd_refl _))

private theorem level_mem {q : ℕ} {x : ℕ × ℕ} (hx : x ∈ sourcePairs s.N s.a q s.J s.K) :
    prodNat x ∈ levels s := by
  obtain ⟨hpos,hN,_⟩ := prod_source hx
  have hc := (mem_filter.mp (mem_filter.mp hx).1).2.2
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hN⟩,(mem_filter.mp hx).2,
    hc.coprime_dvd_right (Nat.mul_dvd_mul_right (dvd_mul_right s.a q) s.N)⟩

theorem source_group (q : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ sourcePairs s.N s.a q s.J s.K, w_fn x*f (prodNat x)) =
      ∑ k ∈ levels s, weight s k*(if k.Coprime q then f k else 0) := by
  rw [← sum_fiberwise_of_maps_to (t := levels s) (g := prodNat) (fun _ hx => level_mem s hx)]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hkN,hK,hc⟩ := mem_filter.mp hk
  by_cases hq : k.Coprime q
  · have hs : (sourcePairs s.N s.a q s.J s.K).filter (fun x => prodNat x = k) =
        (box s).filter (fun x => prodNat x = k) := by
      ext x
      constructor
      · intro hx; exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1,
          (mem_filter.mp hx).2⟩
      · intro hx
        obtain ⟨hx,hp⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,?_,?_⟩,hp ▸ hK⟩,hp⟩
        · exact hp.le.trans (mem_Icc.mp hkN).2
        · change (prodNat x).Coprime (s.a*q*s.N)
          rw [hp,Nat.mul_right_comm s.a q s.N]
          exact hc.mul_right hq
    rw [hs,ite_eq_left hq,weight,sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  · rw [ite_eq_right hq,mul_zero]
    apply sum_eq_zero
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact False.elim (hq (he ▸ (prod_source hx).2.2.coprime_dvd_right (dvd_mul_left q s.a)))

def active (k l : ℕ) : Prop :=
  s.R ≤ s.G*k.lcm l ∧ k.gcd l ≤ s.G₀ ∧ k.lcm l ≤ s.R ∧
    s.R < k.lcm l*⌊(s.N : ℝ)^(1/100000 : ℝ)⌋₊

def localValue (q t k l : ℕ) (I : Finset ℕ) : ℝ :=
  if k.Coprime q ∧ l.Coprime t ∧ pairOK s.R s.G s.G₀ (max q t-min q t) k l then
    nonprincipalAt s.N s.a q t (s.h*s.N) k l s.R I else 0

theorem group_form (q t : ℕ) (I : Finset ℕ) :
    form s q t (fun k l => nonprincipalAt s.N s.a q t (s.h*s.N) k l s.R I) =
      ∑ k ∈ levels s, ∑ l ∈ levels s, weight s k*weight s l*localValue s q t k l I := by
  let F k l := if pairOK s.R s.G s.G₀ (max q t-min q t) k l then
    nonprincipalAt s.N s.a q t (s.h*s.N) k l s.R I else 0
  let T k := ∑ y ∈ sourcePairs s.N s.a t s.J s.K, w_fn y*F k (prodNat y)
  have hleft : form s q t (fun k l => nonprincipalAt s.N s.a q t (s.h*s.N) k l s.R I) =
      ∑ x ∈ sourcePairs s.N s.a q s.J s.K, w_fn x*T (prodNat x) := by
    unfold form pairForm T F
    simp only [sum_filter,mul_sum,mul_ite,mul_zero,mul_assoc]
  rw [hleft,source_group s q]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k.Coprime q
  · rw [ite_eq_left hk]
    dsimp only [T]
    rw [source_group s t,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l.Coprime t
    · rw [ite_eq_left hl]
      by_cases hh : pairOK s.R s.G s.G₀ (max q t-min q t) k l
      · rw [localValue,ite_eq_left ⟨hk,hl,hh⟩]
        dsimp only [F]; rw [ite_eq_left hh,mul_assoc]
      · rw [localValue,ite_eq_right (fun p => hh p.2.2)]
        dsimp only [F]; rw [ite_eq_right hh,mul_zero,mul_zero,mul_zero]
    · rw [ite_eq_right hl,localValue,ite_eq_right (fun p => hl p.2.1),mul_zero,mul_zero,mul_zero]
  · simp only [localValue,hk,false_and,ite_false,mul_zero,sum_const_zero]

def tracePair (A B q t k l : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ k, ∑ ψ : DirichletCharacter ℂ l,
    ((χ (q : ZMod k)/(k.totient : ℂ))*(ψ (t : ZMod l)/(l.totient : ℂ)))*
      ((rowChar s.N s.a χ*rowChar s.N s.a ψ)*
        periodBlock (s.h*s.N) s.R (fun _ _ => A) (fun _ _ => B) ⟨k,χ⟩ ⟨l,ψ⟩)

private theorem trace_identity {k l q t : ℕ} [NeZero k] [NeZero l] (A B : ℕ)
    (hkN : s.N.Coprime k) (hlN : s.N.Coprime l) (hkq : k.Coprime (s.a*q)) (hlt : l.Coprime (s.a*t))
    (hgap : k.gcd l ∣ max q t-min q t) (ha : active s k l) :
    (nonprincipalAt s.N s.a q t (s.h*s.N) k l s.R (Ioc A B) : ℂ) = tracePair s A B q t k l := by
  have he := nonprincipalAt_character_identity (D := s.h*s.N) (Ioc A B) hkN hlN hkq hlt hgap ha.2.2
  have hφ : (k.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos k)).ne'
  have hφ' : (l.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos l)).ne'
  apply mul_left_cancel₀ (mul_ne_zero hφ hφ')
  rw [he,sum_filter,Fintype.sum_prod_type]
  unfold tracePair
  conv_rhs => rw [mul_sum]; enter [2,χ]; rw [mul_sum]
  refine sum_congr rfl fun χ _ => sum_congr rfl fun ψ _ => ?_
  simp only [periodBlock]
  by_cases hp : periodChar χ ψ ≠ 1
  · rw [ite_eq_left hp,ite_eq_left ⟨ha.2.2.1,hp⟩]
    simp only [rowChar,Nat.cast_mul,map_mul]
    field_simp
  · rw [ite_eq_right hp,ite_eq_right (fun h => hp h.2),mul_zero,mul_zero,mul_zero]

private theorem trace_zero {k l q t : ℕ} (A B : ℕ) (hc : ¬k.Coprime q ∨ ¬l.Coprime t) :
    tracePair s A B q t k l = 0 := by
  unfold tracePair
  apply sum_eq_zero
  intro χ _
  apply sum_eq_zero
  intro ψ _
  rcases hc with h | h
  · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime q k).mp (fun h' => h h'.symm)),
      zero_div,zero_mul,zero_mul]
  · rw [MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime t l).mp (fun h' => h h'.symm)),
      zero_div,mul_zero,zero_mul]

theorem local_trace {k l : ℕ} (hk : k ∈ levels s) (hl : l ∈ levels s) (A B q t : ℕ) :
    (localValue s q t k l (Ioc A B) : ℂ) =
      if active s k l ∧ k.gcd l ∣ max q t-min q t then tracePair s A B q t k l else 0 := by
  obtain ⟨hkI,_,hck⟩ := mem_filter.mp hk
  obtain ⟨hlI,_,hcl⟩ := mem_filter.mp hl
  let : NeZero k := ⟨Nat.ne_of_gt (mem_Icc.mp hkI).1⟩
  let : NeZero l := ⟨Nat.ne_of_gt (mem_Icc.mp hlI).1⟩
  obtain ⟨hka,hkN⟩ := Nat.coprime_mul_iff_right.mp hck
  obtain ⟨hla,hlN⟩ := Nat.coprime_mul_iff_right.mp hcl
  by_cases H : k.Coprime q ∧ l.Coprime t ∧ pairOK s.R s.G s.G₀ (max q t-min q t) k l
  · rw [localValue,ite_eq_left H]
    by_cases h : k.lcm l ≤ s.R ∧ s.R < k.lcm l*⌊(s.N : ℝ)^(1/100000 : ℝ)⌋₊
    · have hp : active s k l := ⟨H.2.2.1,H.2.2.2.1,h⟩
      rw [ite_eq_left ⟨hp,H.2.2.2.2⟩]
      exact trace_identity s A B hkN.symm hlN.symm (hka.mul_right H.1) (hla.mul_right H.2.1) H.2.2.2.2 hp
    · rw [ite_eq_right (fun p => h p.1.2.2)]
      simp only [nonprincipalAt,countAt,F_AA_count,principalAt,h,ite_false,sub_self,Complex.ofReal_zero]
  · rw [localValue,ite_eq_right H,Complex.ofReal_zero]
    split_ifs with hp
    · apply (trace_zero s A B ?_).symm
      have hh : pairOK s.R s.G s.G₀ (max q t-min q t) k l := ⟨hp.1.1,hp.1.2.1,hp.2⟩
      tauto
    · rfl

private theorem cross_sum {α β γ δ E : Type*} [AddCommMonoid E]
    (S : Finset α) (T : α → Finset β) (P : Finset γ) (V : γ → Finset δ)
    (F : α → β → γ → δ → E) :
    (∑ i ∈ S, ∑ j ∈ T i, ∑ k ∈ P, ∑ l ∈ V k, F i j k l) =
      ∑ k ∈ P, ∑ l ∈ V k, ∑ i ∈ S, ∑ j ∈ T i, F i j k l := by
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]

private theorem gap_iff (g q t : ℕ) : g ∣ max q t-min q t ↔ q % g = t % g := by
  rcases le_total q t with h | h
  · rw [max_eq_right h,min_eq_left h]; exact (Nat.modEq_iff_dvd' h).symm
  · rw [max_eq_left h,min_eq_right h]; exact (Nat.modEq_iff_dvd' h).symm.trans eq_comm

def residue (g b : ℕ) := (Q s).filter (fun q => q % g = b)

private theorem residue_sum (g : ℕ) (hg : 0 < g) (f : ℕ → ℕ → ℂ) :
    (∑ q ∈ Q s, ∑ t ∈ Q s, if q % g = t % g then f q t else 0) =
      ∑ b ∈ range g, ∑ q ∈ residue s g b, ∑ t ∈ residue s g b, f q t := by
  rw [← sum_fiberwise_of_maps_to (s := Q s) (t := range g) (g := fun q => q % g)
    (fun q _ => mem_range.mpr (Nat.mod_lt q hg))]
  refine sum_congr rfl fun b _ => sum_congr rfl fun q hq => ?_
  rw [(mem_filter.mp hq).2]
  simp only [residue,eq_comm (a := b),← sum_filter]

def resTrace (A B g b k l : ℕ) (c f : ℕ → ℝ) : ℂ :=
  ∑ q ∈ residue s g b, ∑ t ∈ residue s g b, ((c q : ℂ)*(f t : ℂ))*tracePair s A B q t k l

def piece (A B g b : ℕ) (S T : Finset ℕ) (c f : ℕ → ℝ) : ℂ :=
  ∑ k ∈ S, ∑ l ∈ T, if active s k l ∧ k.gcd l = g then
    ((weight s k : ℂ)*(weight s l : ℂ))*resTrace s A B g b k l c f else 0

private theorem split_level {k l : ℕ} (hk : k ∈ levels s) (hl : l ∈ levels s) (A B : ℕ)
    (c f : ℕ → ℝ) :
    (∑ q ∈ Q s, ∑ t ∈ Q s, ((c q : ℂ)*(f t : ℂ))*
      (((weight s k : ℂ)*(weight s l : ℂ))*(localValue s q t k l (Ioc A B) : ℂ))) =
      ∑ g ∈ Icc 1 s.G₀, ∑ b ∈ range g, if active s k l ∧ k.gcd l = g then
        ((weight s k : ℂ)*(weight s l : ℂ))*resTrace s A B g b k l c f else 0 := by
  simp_rw [local_trace s hk hl]
  by_cases ha : active s k l
  swap
  · simp only [ha,false_and,ite_false,mul_zero,sum_const_zero]
  let g := k.gcd l
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp (mem_filter.mp hk).1).1
  have hmem : g ∈ Icc 1 s.G₀ := mem_Icc.mpr ⟨hg,ha.2.1⟩
  simp only [ha,true_and]
  rw [sum_eq_single_of_mem g hmem (fun d _ hd => by
    simp only [show k.gcd l ≠ d from Ne.symm hd,ite_false,sum_const_zero])]
  simp only [g,ite_true]
  let w := (weight s k : ℂ)*(weight s l : ℂ)
  let F q t := (c q : ℂ)*(f t : ℂ)*tracePair s A B q t k l
  calc
    _ = w*(∑ q ∈ Q s, ∑ t ∈ Q s, if q % g = t % g then F q t else 0) := by
      simp_rw [mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun t _ => ?_
      simp only [gap_iff]
      by_cases he : q % g = t % g
      · rw [ite_eq_left he,ite_eq_left he]; dsimp only [w,F]; ring
      · rw [ite_eq_right he,ite_eq_right he]; simp only [mul_zero]
    _ = _ := by rw [residue_sum s g hg,mul_sum]; rfl

theorem bilinear_pieces (A B : ℕ) (c f : ℕ → ℝ) :
    (bilinear s (Ioc A B) c f : ℂ) =
      ∑ g ∈ Icc 1 s.G₀, ∑ b ∈ range g, piece s A B g b (levels s) (levels s) c f := by
  unfold bilinear
  simp only [group_form,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [cross_sum]
  unfold piece
  rw [← cross_sum (S := levels s) (T := fun _ => levels s) (P := Icc 1 s.G₀)
    (V := range) (F := fun k l g b => if active s k l ∧ k.gcd l = g then
      ((weight s k : ℂ)*(weight s l : ℂ))*resTrace s A B g b k l c f else 0)]
  exact sum_congr rfl fun k hk => sum_congr rfl fun l hl => split_level s hk hl A B c f

def bin (k : ℕ) := Nat.log 2 (k-1)
def indices := range (Nat.log 2 s.N+1)
def shell (i : ℕ) := (levels s).filter (fun k => bin k = i)

private theorem bin_mem {k : ℕ} (hk : k ∈ levels s) : bin k ∈ indices s :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.sub_le _ _).trans (mem_Icc.mp (mem_filter.mp hk).1).2)))

theorem shell_subset (i : ℕ) (hK : 1 ≤ s.K) : shell s i ⊆ Ioc (2^i) (2*2^i) := by
  intro k hk
  obtain ⟨hk,hi⟩ := mem_filter.mp hk
  have hn := (mem_filter.mp hk).2.1
  have hh : k-1 ≠ 0 := by omega
  rw [← hi]
  have hl := Nat.pow_log_le_self 2 hh
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k-1)
  rw [pow_succ,Nat.mul_comm] at hu
  exact mem_Ioc.mpr (by unfold bin; omega)

private theorem piece_shells (A B g b : ℕ) (c f : ℕ → ℝ) :
    piece s A B g b (levels s) (levels s) c f =
      ∑ i ∈ indices s, ∑ j ∈ indices s, piece s A B g b (shell s i) (shell s j) c f := by
  let F k l := if active s k l ∧ k.gcd l = g then
    ((weight s k : ℂ)*(weight s l : ℂ))*resTrace s A B g b k l c f else 0
  have hsplit (f : ℕ → ℂ) :
      (∑ i ∈ indices s, ∑ k ∈ shell s i, f k) = ∑ k ∈ levels s, f k :=
    sum_fiberwise_of_maps_to (fun _ hk => bin_mem s hk) f
  change (∑ k ∈ levels s, ∑ l ∈ levels s, F k l) =
    ∑ i ∈ indices s, ∑ j ∈ indices s, ∑ k ∈ shell s i, ∑ l ∈ shell s j, F k l
  rw [← hsplit]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => (hsplit (F k)).symm

def seq (g b : ℕ) (c : ℕ → ℝ) (q : ℕ) : ℂ := if q ∈ residue s g b then c q else 0

private theorem mode_seq (g b : ℕ) (c : ℕ → ℝ) (u : CharMode) :
    modeValue (seq s g b c) 1 (X s) u =
      ∑ q ∈ residue s g b, (c q : ℂ)*(u.2 (q : ZMod u.1)/(u.1.totient : ℂ)) := by
  have hs : (Ico 1 (1+X s)).filter (fun q => q ∈ residue s g b) = residue s g b := by
    ext q
    rw [mem_filter,and_iff_right_iff_imp]
    intro hq
    have h := mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1
    exact mem_Ico.mpr ⟨h.1,by omega⟩
  rw [modeValue,Conjectures.Goldbach.MultiplicativeLargeSieve_aux.charSum,sum_div]
  simp only [seq,ite_mul,zero_mul,ite_div,zero_div,← sum_filter,hs,mul_div_assoc]

def blockMask (g : ℕ) (S T : Finset ℕ) (u v : CharMode) : ℂ :=
  if u.1 ∈ S ∧ v.1 ∈ T ∧ active s u.1 v.1 ∧ u.1.gcd v.1 = g then
    ((weight s u.1 : ℂ)*(weight s v.1 : ℂ))*(rowChar s.N s.a u.2*rowChar s.N s.a v.2)
  else 0

private theorem expand_product {α β : Type*} (S : Finset α) (T : Finset β)
    (u : α → ℂ) (v : β → ℂ) (E : ℂ) :
    (∑ i ∈ S, u i)*(∑ j ∈ T, v j)*E = ∑ i ∈ S, ∑ j ∈ T, (u i*v j)*E := by
  simp only [sum_mul,mul_sum]; exact sum_comm

private theorem block_level (A B k l g b : ℕ) (S T : Finset ℕ) (c f : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ k, ∑ ψ : DirichletCharacter ℂ l,
      (modeValue (seq s g b c) 1 (X s) ⟨k,χ⟩*modeValue (seq s g b f) 1 (X s) ⟨l,ψ⟩)*
        (blockMask s g S T ⟨k,χ⟩ ⟨l,ψ⟩*
          periodBlock (s.h*s.N) s.R (fun _ _ => A) (fun _ _ => B) ⟨k,χ⟩ ⟨l,ψ⟩)) =
      if k ∈ S ∧ l ∈ T ∧ active s k l ∧ k.gcd l = g then
        ((weight s k : ℂ)*(weight s l : ℂ))*resTrace s A B g b k l c f else 0 := by
  by_cases h : k ∈ S ∧ l ∈ T ∧ active s k l ∧ k.gcd l = g
  swap
  · simp only [blockMask,h,ite_false,zero_mul,mul_zero,sum_const_zero]
  simp only [blockMask,h,true_and,ite_true]
  simp_rw [mode_seq,expand_product]
  rw [cross_sum]
  unfold resTrace tracePair
  simp_rw [mul_sum]
  exact sum_congr rfl fun q _ => sum_congr rfl fun t _ => sum_congr rfl fun χ _ =>
    sum_congr rfl fun ψ _ => by ring

def charBlock (A B K H g b : ℕ) (S T : Finset ℕ) (c f : ℕ → ℝ) :=
  ∑ u ∈ allModes K, ∑ v ∈ allModes H,
    (modeValue (seq s g b c) 1 (X s) u*modeValue (seq s g b f) 1 (X s) v)*
      (blockMask s g S T u v*periodBlock (s.h*s.N) s.R (fun _ _ => A) (fun _ _ => B) u v)

theorem piece_eq_charBlock (A B K H g b : ℕ) (S T : Finset ℕ) (c f : ℕ → ℝ)
    (hS : S ⊆ Ioc K (2*K)) (hT : T ⊆ Ioc H (2*H)) :
    piece s A B g b S T c f = charBlock s A B K H g b S T c f := by
  let F k l := if k ∈ S ∧ l ∈ T ∧ active s k l ∧ k.gcd l = g then
    ((weight s k : ℂ)*(weight s l : ℂ))*resTrace s A B g b k l c f else 0
  have he : charBlock s A B K H g b S T c f = ∑ k ∈ Ioc K (2*K), ∑ l ∈ Ioc H (2*H), F k l := by
    unfold charBlock allModes
    simp_rw [sum_sigma]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => block_level s A B k l g b S T c f
  rw [he]
  calc
    _ = ∑ k ∈ S, ∑ l ∈ T, F k l := by
      unfold piece
      exact sum_congr rfl fun k hk => sum_congr rfl fun l hl => by simp only [F,hk,hl,true_and]
    _ = ∑ k ∈ S, ∑ l ∈ Ioc H (2*H), F k l := sum_congr rfl fun k _ =>
      sum_subset hT fun l _ hl => by simp only [F,hl,false_and,and_false,ite_false]
    _ = _ := sum_subset hS fun k _ hk => by simp only [F,hk,false_and,ite_false,sum_const_zero]

private theorem mask_le {E : ℝ} (g : ℕ) (S T : Finset ℕ) (hE : 0 ≤ E)
    (hS : ∀ k ∈ S, |weight s k| ≤ E) (hT : ∀ l ∈ T, |weight s l| ≤ E)
    (u v : CharMode) : ‖blockMask s g S T u v‖ ≤ E^2 := by
  have ht (u : CharMode) : ‖rowChar s.N s.a u.2‖ ≤ 1 := by
    rw [rowChar,norm_mul]
    exact (mul_le_mul (DirichletCharacter.norm_le_one ..) (DirichletCharacter.norm_le_one ..)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  unfold blockMask
  split_ifs with h
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul (mul_le_mul (hS _ h.1) (hT _ h.2.1) (abs_nonneg _) hE)
      (mul_le_mul (ht u) (ht v) (norm_nonneg _) zero_le_one) (by positivity) (by positivity)).trans_eq
    ring
  · rw [norm_zero]; exact sq_nonneg _

private theorem level_cost_le {B : ℝ} (K : ℕ) (hB : 0 ≤ B)
    (hdiv : ∀ n ≤ 2*K, (n.divisors.card : ℝ) ≤ B) :
    levelCost K ≤ B*(1+Real.log ((2*K : ℕ) : ℝ)) := by
  unfold levelCost
  apply (sum_le_sum (g := fun n : ℕ => B*(1/(n : ℝ))) (fun n hn => ?_)).trans
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (harmonic_sum_le _) hB
  · obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    exact (recip_totient hn₁).trans ((div_le_div_of_nonneg_right (hdiv _ hn₂) (Nat.cast_nonneg _)).trans_eq
      (by ring))

def blockConstant := regime2_fixed_block_bound.choose

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem piece_estimate {N a h V W R : ℕ} (hn : 4 ≤ N) (hr : rowAssumptions N a h V W R)
    (hb : 1 ≤ budget N) (hlog : 3+Real.log (N : ℝ) ≤ budget N)
    (hdiv : ∀ n ≤ N^50, (n.divisors.card : ℝ) ≤ budget N)
    (A B i j g b : ℕ) (c f : ℕ → ℝ)
    (hc : ∀ q ∈ Q (frozenRow N a h V W R), |c q| ≤ (budget N)^2)
    (hf : ∀ q ∈ Q (frozenRow N a h V W R), |f q| ≤ (budget N)^2) :
    let s := frozenRow N a h V W R
    ‖piece s A B g b (shell s i) (shell s j) c f‖ ≤ blockConstant*((N : ℝ)^2/R)/(budget N)^19000 := by
  intro s
  let Z := budget N
  have hZ : 0 < Z := zero_lt_one.trans_le hb
  have hC : 0 < blockConstant := regime2_fixed_block_bound.choose_spec.1
  have hn₁ : 1 ≤ N := by omega
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hn₁
  have hlog' : Real.log (N : ℝ) ≤ Z := by dsimp only [Z]; linarith
  obtain ⟨ha,hh,_,_,_,hhL,_,_,_,hR,hRN⟩ := hr
  have hrp : (0 : ℝ) < R := by exact_mod_cast hR
  have hK : 1 ≤ s.K := (Nat.le_floor (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/250))).trans (le_max_left ..)
  let S := shell s i
  let T := shell s j
  let K := 2^i
  let H := 2^j
  by_cases huse : ∃ k ∈ S, ∃ l ∈ T, active s k l ∧ k.gcd l = g
  swap
  · have he : piece s A B g b S T c f = 0 := by
      unfold piece
      exact sum_eq_zero fun k hk => sum_eq_zero fun l hl => ite_eq_right (fun p => huse ⟨k,hk,l,hl,p⟩)
    rw [he,norm_zero]; positivity
  obtain ⟨k,hk,l,hl,hact,_⟩ := huse
  have hS : S ⊆ Ioc K (2*K) := shell_subset s i hK
  have hT : T ⊆ Ioc H (2*H) := shell_subset s j hK
  have hkS : k ∈ levels s := (mem_filter.mp hk).1
  have hlT : l ∈ levels s := (mem_filter.mp hl).1
  have hkN := (mem_Icc.mp (mem_filter.mp hkS).1).2
  have hlN := (mem_Icc.mp (mem_filter.mp hlT).1).2
  have hKk := (mem_Ioc.mp (hS hk)).1.le
  have hHl := (mem_Ioc.mp (hT hl)).1.le
  have hRN' : (R : ℝ) ≤ N := hRN.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  have hL₂ (m : ℕ) (hm : 0 < m) (hmN : m ≤ N) : 1+Real.log (2*(m : ℝ)) ≤ Z := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hm.ne')]
    have hh := Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmN : (m : ℝ) ≤ N)
    dsimp only [Z]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hτ (m : ℕ) (hm : m ≤ N) := hdiv m (hm.trans (Nat.le_self_pow (by decide) N))
  have hw (m : ℕ) (hm : m ∈ levels s) : |weight s m| ≤ Z^2 := by
    obtain ⟨hpos,hmax⟩ := mem_Icc.mp (mem_filter.mp hm).1
    exact (weight_le s hm).trans ((mul_le_mul (hτ m hmax)
      ((Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmax : (m : ℝ) ≤ N)).trans hlog')
      (Real.log_natCast_nonneg _) hZ.le).trans_eq (sq Z).symm)
  have hlevel (d : ℕ) (hd : 0 < d) (hdN : d ≤ N) : levelCost d ≤ Z^2 := by
    have hd' : 2*d ≤ N^50 := (by rw [sq]; exact Nat.mul_le_mul (by omega : 2 ≤ N) hdN : 2*d ≤ N^2).trans
      (Nat.pow_le_pow_right hn₁ (by decide))
    have hh' := level_cost_le d hZ.le (fun n nh => hdiv _ (nh.trans hd'))
    push_cast at hh'
    exact hh'.trans ((mul_le_mul_of_nonneg_left (hL₂ d hd hdN) hZ.le).trans_eq (sq Z).symm)
  have hL := hlevel K (by dsimp only [K]; positivity) (hKk.trans hkN)
  have hL' := hlevel H (by dsimp only [H]; positivity) (hHl.trans hlN)
  have hDN : h*N ≤ N^50 := by
    have hlogN : Real.log (N : ℝ) ≤ N := by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)]
    have hcap : h ≤ N^15 := by exact_mod_cast hhL.trans (pow_le_pow_left₀ (Real.log_nonneg hx) hlogN 15)
    exact (Nat.mul_le_mul_right _ hcap).trans ((pow_succ N 15).symm.le.trans
      (Nat.pow_le_pow_right hn₁ (by decide)))
  have hX : (X s : ℝ) ≤ (N : ℝ)/R := by
    apply (le_div_iff₀ hrp).mpr
    exact_mod_cast ((Nat.mul_le_mul_left (X s) (Nat.le_mul_of_pos_left R ha)).trans
      ((Nat.div_mul_le_self (N-1) (a*R)).trans (Nat.sub_le _ _)))
  have hseq (c : ℕ → ℝ) (hc : ∀ q ∈ Q s, |c q| ≤ Z^2) (n : ℕ) :
      ‖seq s g b c n‖ ≤ Z^2 := by
    unfold seq
    split_ifs with hmem
    · simpa only [Complex.norm_real,Real.norm_eq_abs] using hc n (mem_filter.mp hmem).1
    · rw [norm_zero]; exact sq_nonneg _
  let den : ℂ := ((Z^4 : ℝ) : ℂ)
  have hd : den ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hZ 4).ne'
  have hdn : ‖den‖ = Z^4 := by rw [show den = _ from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  let m u v := blockMask s g S T u v/den
  have hm (u v : CharMode) : ‖m u v‖ ≤ 1 := by
    rw [show m u v = _ from rfl,norm_div,hdn,div_le_one (pow_pos hZ 4)]
    exact (mask_le s g S T (sq_nonneg Z) (fun k hk => hw k (mem_filter.mp hk).1)
      (fun l hl => hw l (mem_filter.mp hl).1) u v).trans_eq (by ring)
  let F (u v : CharMode) := (modeValue (seq s g b c) 1 (X s) u*modeValue (seq s g b f) 1 (X s) v)*
    (m u v*periodBlock (h*N) R (fun _ _ => A) (fun _ _ => B) u v)
  have he : charBlock s A B K H g b S T c f = den*∑ u ∈ allModes K, ∑ v ∈ allModes H, F u v := by
    unfold charBlock
    simp_rw [mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp only [F,m,s,frozenRow]; field_simp
  have hh' := regime2_fixed_block_bound.choose_spec.2 N k l (h*N) R K H 1 (X s) 1 (X s)
    (Z^2) (Z^2) (seq s g b c) (seq s g b f) (fun _ _ => A) (fun _ _ => B) m hn₁ (Nat.mul_pos hh hn₁)
    hR hKk hHl hX hX ((le_max_right ..).trans_lt (mem_filter.mp hkS).2.1)
    ((le_max_right ..).trans_lt (mem_filter.mp hlT).2.1) hact.2.1 hact.2.2.1 hRN
    (sq_nonneg _) (sq_nonneg _) (fun n _ => hseq c hc n) (fun n _ => hseq f hf n) (fun u _ v _ => hm u v)
  rw [piece_eq_charBlock s A B K H g b S T c f hS hT,he,norm_mul,hdn]
  apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ Z^4)).trans
  have hlg : Real.log (2*(R : ℝ)) ≤ Z := by linarith [hL₂ R hR (by exact_mod_cast hRN')]
  have hr₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlg₀ := Real.log_nonneg (show (1 : ℝ) ≤ 2*R by linarith only [hr₁])
  have hlev₀ (d : ℕ) : 0 ≤ levelCost d := by unfold levelCost; positivity
  have hprod : ((h*N).divisors.card : ℝ)*Real.log (2*(R : ℝ))*levelCost K*levelCost H*Z^2*Z^2 ≤
      Z*Z*(Z^2)*(Z^2)*Z^2*Z^2 := by
    have h₁ := mul_le_mul (hdiv _ hDN) hlg hlg₀ hZ.le
    have h₂ := mul_le_mul h₁ hL (hlev₀ K) (mul_nonneg hZ.le hZ.le)
    have h₃ := mul_le_mul h₂ hL' (hlev₀ H) (by positivity : 0 ≤ Z*Z*Z^2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (sq_nonneg Z)) (sq_nonneg Z)
  have hneg : (N : ℝ)^(-(399/20000 : ℝ)) = 1/Z^19950 := by
    rw [Real.rpow_neg (Nat.cast_nonneg _),show Z^19950 = _ from budget_pow N 19950]
    norm_num
  rw [hneg]
  change Z^4*(blockConstant*_*_*_) ≤ blockConstant*((N : ℝ)^2/R)/Z^19000
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprod hC.le) (by positivity : 0 ≤ (N : ℝ)^2/R))
      (by positivity : 0 ≤ 1/Z^19950)) (by positivity : 0 ≤ Z^4)) _
  calc
    _ = blockConstant*((N : ℝ)^2/R)/Z^19936 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hZ _) (pow_le_pow_right₀ hb (by decide))

private theorem norm_card {S : Finset ℕ} {f : ℕ → ℂ} {E : ℝ} (h : ∀ i ∈ S, ‖f i‖ ≤ E) :
    ‖∑ i ∈ S, f i‖ ≤ (S.card : ℝ)*E :=
  (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

private theorem indices_card {N a h V W R : ℕ} (hn : 1 ≤ N) (hlog : 3+Real.log (N : ℝ) ≤ budget N) :
    ((indices (frozenRow N a h V W R)).card : ℝ) ≤ 2*budget N := by
  have hl : (2 : ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
  have hh := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at hh
  have hp : (1/2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num
  have hx := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (Nat.log 2 N) (α := ℝ))
  simp only [indices,frozenRow,card_range,Nat.cast_add,Nat.cast_one]
  linarith only [hh,hx,hlog]

set_option maxRecDepth 8192 in
theorem fixed_rows : FixedRows := by
  obtain ⟨N₀,h₀,hbudget⟩ := budget_eventual
  have hC : 0 < blockConstant := regime2_fixed_block_bound.choose_spec.1
  refine ⟨4*blockConstant,by positivity,N₀,h₀,?_⟩
  intro N hN _ a h V W R hr _ s L U hL c f hc hf
  have hn := h₀.trans hN
  have hn₁ : 1 ≤ N := by omega
  obtain ⟨hb,hlog,hdiv⟩ := hbudget N hN
  let Z := budget N
  have hZ : 0 < Z := zero_lt_one.trans_le hb
  let E := blockConstant*((N : ℝ)^2/R)/Z^19000
  have he : 0 ≤ E := by dsimp only [E]; positivity
  have hI : Ico L U = Ioc (L-1) (U-1) := by ext r; simp only [mem_Ico,mem_Ioc]; omega
  have hfull := bilinear_pieces s (L-1) (U-1) c f
  rw [← hI] at hfull
  simp_rw [piece_shells] at hfull
  have hnorm := congrArg norm hfull
  simp only [Complex.norm_real,Real.norm_eq_abs] at hnorm
  rw [hnorm]
  have hd : ((indices s).card : ℝ) ≤ 2*Z := indices_card hn₁ hlog
  have hg : (s.G₀ : ℝ) ≤ Z^50 := by
    apply (Nat.floor_le (by positivity : 0 ≤ (N : ℝ)^(1/20000 : ℝ))).trans_eq
    rw [show Z^50 = _ from budget_pow N 50]; norm_num
  have hpiece g b i j := piece_estimate hn hr hb hlog hdiv (L-1) (U-1) i j g b c f hc hf
  have hj g b i := (norm_card (fun j (_ : j ∈ indices s) => hpiece g b i j)).trans
    (mul_le_mul_of_nonneg_right hd he)
  have hi g b := (norm_card (fun i (_ : i ∈ indices s) => hj g b i)).trans
    (mul_le_mul_of_nonneg_right hd (by positivity))
  have hg' g (hg' : g ∈ Icc 1 s.G₀) : ((range g).card : ℝ) ≤ Z^50 := by
    rw [card_range]; exact (by exact_mod_cast (mem_Icc.mp hg').2 : (g : ℝ) ≤ s.G₀).trans hg
  have hgg g (h : g ∈ Icc 1 s.G₀) := (norm_card (fun b (_ : b ∈ range g) => hi g b)).trans
    (mul_le_mul_of_nonneg_right (hg' g h) (by positivity))
  apply (norm_card hgg).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  apply (mul_le_mul_of_nonneg_right hg (by positivity)).trans
  calc
    _ = 4*blockConstant*((N : ℝ)^2/R)/Z^18898 := by
      change Z^50*(Z^50*(2*Z*(2*Z*(blockConstant*((N : ℝ)^2/R)/Z^19000)))) = _
      field_simp; norm_num
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hZ _) (pow_le_pow_right₀ hb (by decide))

end RegimeTwo

theorem regime2_nonprincipal_frozen_bound : frozenBound (regime2Mask nonprincipalAt) :=
  RegimeTwo.nonprincipal_of_fixed_rows RegimeTwo.fixed_rows

theorem regime2_frozen_bound_of_mertens {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ C*(X : ℝ)^(4/5 : ℝ)) :
    frozenBound regime2CountAt :=
  (regime2_iff_nonprincipal hC hm).mpr regime2_nonprincipal_frozen_bound

/-- The two inputs are exactly `riemannHypothesis` and
`Conjectures.NegMoments.MertensLiouvilleRhClosure` in the full proof environment. -/
theorem regime2_frozen_bound_of_rh_closure (rh : RiemannHypothesis)
    (closure : RiemannHypothesis → ∃ c A x₀ : ℝ, 0 < c ∧ 0 < A ∧ Real.exp 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤
        A*Real.sqrt x*Real.exp (c*Real.sqrt (Real.log x)/Real.log (Real.log x)) ∧
        |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.liouville n : ℝ)| ≤
          A*Real.sqrt x*Real.exp (c*Real.sqrt (Real.log x)/Real.log (Real.log x))) :
    frozenBound regime2CountAt := by
  obtain ⟨c,A,x₀,hc,hA,h₀,H⟩ := closure rh
  obtain ⟨C,hC,hm⟩ := mertens_of_rh_envelope ⟨c,A,x₀,hc,hA,h₀,fun x hx => (H x hx).1⟩
  exact regime2_frozen_bound_of_mertens hC hm

end

end GoldbachDenseDivisors
