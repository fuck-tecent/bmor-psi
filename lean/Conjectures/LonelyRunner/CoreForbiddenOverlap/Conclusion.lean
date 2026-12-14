import Conjectures.LonelyRunner.CoreForbiddenOverlap.Minimum

open Finset MeasureTheory
namespace CoreOverlap

noncomputable def target (k : ℕ) : ℝ := 3/190 + ((k:ℝ)-3)*(7/500)

theorem bound_three {T : Finset ℕ} (hp : positive T) (hc : T.card = 3) :
    target T.card ≤ saving T := by
  obtain ⟨x,hx,y,hy,hxy,hf⟩ := first_pair (T:=T) (by omega)
  have hy' : y ∈ T.erase x := mem_erase.mpr ⟨hxy.ne',hy⟩
  have hn : ((T.erase x).erase y).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem hy',card_erase_of_mem hx]
    omega)
  obtain ⟨z,hz⟩ := hn
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  have hyz := hf z hz hzx hzy
  have hs : ({x,y,z} : Finset ℕ) ⊆ T := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have he : ({x,y,z} : Finset ℕ) = T := eq_of_subset_of_card_le hs (by
    simp [hc, hxy.ne,hyz.ne,(hxy.trans hyz).ne])
  rw [hc, ← he, saving_three (hp x hx) hxy hyz]
  simpa only [target,Nat.cast_ofNat,sub_self,zero_mul,add_zero] using
    (triple_result (hp x hx) hxy hyz).1

theorem unscale_special {a b c g : ℕ} (hg : 0 < g)
    (h : special (g*a) (g*b) (g*c)) : special a b c := by
  rw [special,← Nat.mul_add,primitive_scale hg] at h
  exact h.imp_left (Nat.eq_of_mul_eq_mul_left hg)

theorem primitive_set {T : Finset ℕ} (hp : positive T) (hn : T.Nonempty)
    (hs : structuredSet T) :
    ∃ U : Finset ℕ, U.card = T.card ∧ positive U ∧ U.gcd id = 1 ∧
      structuredSet U ∧ saving U = saving T := by
  let d := T.gcd id
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨x,hx⟩ := hn
    exact (hp x hx).ne' (Finset.gcd_eq_zero_iff.mp h x hx)
  obtain ⟨f,hf,hg⟩ := Finset.extract_gcd id hn
  let U := T.image f
  have eq : U.image (fun a => d*a) = T := by
    rw [show U = T.image f from rfl,image_image]
    have hm : T.image ((fun a => d*a) ∘ f) = T.image id := image_congr
      (fun a ha => (hf a ha).symm)
    rw [hm,image_id]
  have hi : Function.Injective (fun a : ℕ => d*a) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hd e
  have mem {a} (ha : a ∈ U) : d*a ∈ T := eq ▸ mem_image_of_mem (fun a => d*a) ha
  refine ⟨U,?_,?_,?_,?_,?_⟩
  · exact (card_image_of_injective U hi).symm.trans (congrArg Finset.card eq)
  · intro a ha
    exact Nat.pos_of_ne_zero fun e => (hp _ (mem ha)).ne' (by rw [e,mul_zero])
  · exact (Finset.gcd_eq_gcd_image (s:=T) (f:=f)).symm.trans hg
  · intro a b c ha hb hc hab hbc
    exact unscale_special hd (hs _ _ _ (mem ha) (mem hb) (mem hc)
      (Nat.mul_lt_mul_of_pos_left hab hd) (Nat.mul_lt_mul_of_pos_left hbc hd))
  · exact (saving_scale hd U).symm.trans (congrArg saving eq)

theorem structured_bound {T : Finset ℕ} (hp : positive T) (hc : 4 ≤ T.card)
    (hs : structuredSet T) : target T.card ≤ saving T := by
  obtain ⟨U,he,hu,hg,h',he'⟩ := primitive_set hp (card_pos.mp (by omega)) hs
  rw [← he, ← he']
  rcases classify (hc.trans he.ge) hu hg h' with h|h
  · have hh : 31/1008 ≤ saving U := least_four.2 ⟨U,h,rfl⟩
    exact le_trans (by rw [(four_small h).1]; norm_num [target]) hh
  · have hh : 1957/42900 ≤ saving U := least_five.2 ⟨U,h,rfl⟩
    exact le_trans (by rw [(five_small h).1]; norm_num [target]) hh

theorem take_out {T : Finset ℕ} {a b c : ℕ} (hp : positive T)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : b ≠ a) (hac : c ≠ a)
    (h : 7/500 ≤ vol (bad a ∩ (bad b ∪ bad c))) :
    saving (T.erase a) + 7/500 ≤ saving T := by
  have hs : bad b ∪ bad c ⊆ forbidden (T.erase a) := by
    rintro t (hb'|hc')
    · exact ⟨b,mem_erase.mpr ⟨hab,hb⟩,hb'⟩
    · exact ⟨c,mem_erase.mpr ⟨hac,hc⟩,hc'⟩
  have hv : vol (bad a ∩ (bad b ∪ bad c)) ≤ vol (bad a ∩ forbidden (T.erase a)) :=
    measureReal_mono (Set.inter_subset_inter_right _ hs)
      (smallVol (Set.inter_subset_left.trans (bad_sub a)))
  have he := saving_insert (hp a ha) (notMem_erase a T)
  rw [insert_erase ha] at he
  exact (add_le_add_right (h.trans hv) _).trans he.ge

theorem deletion {T : Finset ℕ} (hp : positive T) (hn : ¬ structuredSet T) :
    ∃ v ∈ T, saving (T.erase v) + 7/500 ≤ saving T := by
  unfold structuredSet at hn
  push Not at hn
  obtain ⟨a,b,c,ha,hb,hc,hab,hbc,hs⟩ := hn
  have hg := (triple_result (hp a ha) hab hbc).2.resolve_left hs
  rw [gain,le_max_iff,le_max_iff] at hg
  rcases hg with h|h|h
  · exact ⟨a,ha,take_out hp ha hb hc hab.ne' (hab.trans hbc).ne' h⟩
  · exact ⟨b,hb,take_out hp hb ha hc hab.ne hbc.ne' h⟩
  · exact ⟨c,hc,take_out hp hc ha hb (hab.trans hbc).ne hbc.ne h⟩

theorem general_bound (T : Finset ℕ) (hp : positive T) (hc : 3 ≤ T.card) :
    target T.card ≤ saving T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h₃ : T.card = 3
    · exact bound_three hp h₃
    by_cases hs : structuredSet T
    · exact structured_bound hp (by omega) hs
    obtain ⟨v,hv,hd⟩ := deletion hp hs
    have he := card_erase_add_one hv
    have hl := ih (T.erase v) (erase_ssubset hv) (fun x hx => hp x (mem_erase.mp hx).2) (by omega)
    have he' : ((T.erase v).card:ℝ) + 1 = T.card := by exact_mod_cast he
    unfold target at hl ⊢
    linarith only [hl,hd,he']

def exc : Finset (ℕ × ℕ × ℕ) := exceptions.toFinset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem exc_count : exc.card = 138 := by
  decide +kernel

theorem exc_bound (q : ℕ × ℕ × ℕ) (hq : q ∈ exc) : q.2.2 ≤ 90 := by
  rcases q with ⟨a,b,c⟩
  exact (listed_props (List.mem_toFinset.mp hq)).2.2.2.1

end CoreOverlap
