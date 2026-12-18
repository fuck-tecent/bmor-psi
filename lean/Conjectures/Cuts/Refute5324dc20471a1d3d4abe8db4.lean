import Mathlib
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.Core
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B01
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B02
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B03
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B04
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B05
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B06
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B07
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B08
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B09
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B10
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.B11
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L01
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L02
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L03
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L04
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L05
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L06
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L07
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L08
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L09
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L10
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L11
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L12
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L13
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L14
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L15
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L16
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L17
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L18
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L19
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L20
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L21
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L22
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L23
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L24
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L25
import Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4.L26

open Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4

theorem Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4 : ¬ (by
  classical
  exact
    ∀ α : ℂ, ‖α‖ = 1 → IsAlgebraic ℚ α → ¬ IsIntegral ℤ α → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 3, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α^n ∨ (y : ℂ) - x = -(α^n)) → c x ≠ c y) := by
  intro hAll
  rcases exists_unit_root with ⟨α, t₀, hnorm, hsum, hQ, hP⟩
  have hAlg : IsAlgebraic ℚ α := isAlgebraic_of_aeval_P hP
  have hNotInt : ¬ IsIntegral ℤ α := not_isIntegral_root hsum hQ
  rcases hAll α hnorm hAlg hNotInt with ⟨c, hc⟩
  rcases monodromy_seq hP c hc with ⟨seq, hvalid⟩
  have hB1 : ∀ a : Fin 6, B_1 a = [(1, 0)] := by decide
  have h1 : ∃ seq : ℕ → Fin 6, ValidSeq seq ∧ ∀ k, inLayer 1 bB_1 B_1 (subwordBase6 seq k 1) :=
    ⟨seq, hvalid, base_layer1 B_1 hB1 seq⟩
  have h2 := layer_step_sound 1 (2 ^ 56) bB_1 (2 ^ 32) bB_2 (by decide) qT_1 pref_1 B_1 R_1 B_2 chk_1 h1
  have h3 := layer_step_sound 2 (2 ^ 56) bB_2 (2 ^ 32) bB_3 (by decide) qT_2 pref_2 B_2 R_2 B_3 chk_2 h2
  have h4 := layer_step_sound 3 (2 ^ 60) bB_3 (2 ^ 36) bB_4 (by decide) qT_3 pref_3 B_3 R_3 B_4 chk_3 h3
  have h5 := layer_step_sound 4 (2 ^ 60) bB_4 (2 ^ 36) bB_5 (by decide) qT_4 pref_4 B_4 R_4 B_5 chk_4 h4
  have h6 := layer_step_sound 5 (2 ^ 64) bB_5 (2 ^ 40) bB_6 (by decide) qT_5 pref_5 B_5 R_5 B_6 chk_5 h5
  have h7 := layer_step_sound 6 (2 ^ 68) bB_6 (2 ^ 44) bB_7 (by decide) qT_6 pref_6 B_6 R_6 B_7 chk_6 h6
  have h8 := layer_step_sound 7 (2 ^ 68) bB_7 (2 ^ 44) bB_8 (by decide) qT_7 pref_7 B_7 R_7 B_8 chk_7 h7
  have h9 := layer_step_sound 8 (2 ^ 72) bB_8 (2 ^ 48) bB_9 (by decide) qT_8 pref_8 B_8 R_8 B_9 chk_8 h8
  have h10 := layer_step_sound 9 (2 ^ 76) bB_9 (2 ^ 52) bB_10 (by decide) qT_9 pref_9 B_9 R_9 B_10 chk_9 h9
  have h11 := layer_step_sound 10 (2 ^ 76) bB_10 (2 ^ 52) bB_11 (by decide) qT_10 pref_10 B_10 R_10 B_11 chk_10 h10
  have h12 := layer_step_sound 11 (2 ^ 80) bB_11 (2 ^ 56) bB_12 (by decide) qT_11 pref_11 B_11 R_11 B_12 chk_11 h11
  have h13 := layer_step_sound 12 (2 ^ 84) bB_12 (2 ^ 60) bB_13 (by decide) qT_12 pref_12 B_12 R_12 B_13 chk_12 h12
  have h14 := layer_step_sound 13 (2 ^ 84) bB_13 (2 ^ 60) bB_14 (by decide) qT_13 pref_13 B_13 R_13 B_14 chk_13 h13
  have h15 := layer_step_sound 14 (2 ^ 88) bB_14 (2 ^ 64) bB_15 (by decide) qT_14 pref_14 B_14 R_14 B_15 chk_14 h14
  have h16 := layer_step_sound 15 (2 ^ 92) bB_15 (2 ^ 68) bB_16 (by decide) qT_15 pref_15 B_15 R_15 B_16 chk_15 h15
  have h17 := layer_step_sound 16 (2 ^ 92) bB_16 (2 ^ 68) bB_17 (by decide) qT_16 pref_16 B_16 R_16 B_17 chk_16 h16
  have h18 := layer_step_sound 17 (2 ^ 96) bB_17 (2 ^ 72) bB_18 (by decide) qT_17 pref_17 B_17 R_17 B_18 chk_17 h17
  have h19 := layer_step_sound 18 (2 ^ 96) bB_18 (2 ^ 72) bB_19 (by decide) qT_18 pref_18 B_18 R_18 B_19 chk_18 h18
  have h20 := layer_step_sound 19 (2 ^ 100) bB_19 (2 ^ 76) bB_20 (by decide) qT_19 pref_19 B_19 R_19 B_20 chk_19 h19
  have h21 := layer_step_sound 20 (2 ^ 104) bB_20 (2 ^ 80) bB_21 (by decide) qT_20 pref_20 B_20 R_20 B_21 chk_20 h20
  have h22 := layer_step_sound 21 (2 ^ 104) bB_21 (2 ^ 80) bB_22 (by decide) qT_21 pref_21 B_21 R_21 B_22 chk_21 h21
  have h23 := layer_step_sound 22 (2 ^ 108) bB_22 (2 ^ 84) bB_23 (by decide) qT_22 pref_22 B_22 R_22 B_23 chk_22 h22
  have h24 := layer_step_sound 23 (2 ^ 112) bB_23 (2 ^ 88) bB_24 (by decide) qT_23 pref_23 B_23 R_23 B_24 chk_23 h23
  have h25 := layer_step_sound 24 (2 ^ 112) bB_24 (2 ^ 88) bB_25 (by decide) qT_24 pref_24 B_24 R_24 B_25 chk_24 h24
  have h26 := layer_step_sound 25 (2 ^ 116) bB_25 (2 ^ 92) bB_26 (by decide) qT_25 pref_25 B_25 R_25 B_26 chk_25 h25
  have h27 := layer_step_sound 26 (2 ^ 120) bB_26 (2 ^ 96) bB_27 (by decide) qT_26 pref_26 B_26 R_26 B_27 chk_26 h26
  have h28 := layer_step_sound 27 (2 ^ 120) bB_27 (2 ^ 96) bB_28 (by decide) qT_27 pref_27 B_27 R_27 B_28 chk_27 h27
  have h29 := layer_step_sound 28 (2 ^ 124) bB_28 (2 ^ 100) bB_29 (by decide) qT_28 pref_28 B_28 R_28 B_29 chk_28 h28
  have h30 := layer_step_sound 29 (2 ^ 128) bB_29 (2 ^ 104) bB_30 (by decide) qT_29 pref_29 B_29 R_29 B_30 chk_29 h29
  have h31 := layer_step_sound 30 (2 ^ 128) bB_30 (2 ^ 104) bB_31 (by decide) qT_30 pref_30 B_30 R_30 B_31 chk_30 h30
  have h32 := layer_step_sound 31 (2 ^ 132) bB_31 (2 ^ 108) bB_32 (by decide) qT_31 pref_31 B_31 R_31 B_32 chk_31 h31
  have h33 := layer_step_sound 32 (2 ^ 136) bB_32 (2 ^ 112) bB_33 (by decide) qT_32 pref_32 B_32 R_32 B_33 chk_32 h32
  have h34 := layer_step_sound 33 (2 ^ 136) bB_33 (2 ^ 112) bB_34 (by decide) qT_33 pref_33 B_33 R_33 B_34 chk_33 h33
  have h35 := layer_step_sound 34 (2 ^ 140) bB_34 (2 ^ 116) bB_35 (by decide) qT_34 pref_34 B_34 R_34 B_35 chk_34 h34
  have h36 := layer_step_sound 35 (2 ^ 140) bB_35 (2 ^ 116) bB_36 (by decide) qT_35 pref_35 B_35 R_35 B_36 chk_35 h35
  have h37 := layer_step_sound 36 (2 ^ 144) bB_36 (2 ^ 120) bB_37 (by decide) qT_36 pref_36 B_36 R_36 B_37 chk_36 h36
  have h38 := layer_step_sound 37 (2 ^ 148) bB_37 (2 ^ 124) bB_38 (by decide) qT_37 pref_37 B_37 R_37 B_38 chk_37 h37
  have h39 := layer_step_sound 38 (2 ^ 148) bB_38 (2 ^ 124) bB_39 (by decide) qT_38 pref_38 B_38 R_38 B_39 chk_38 h38
  have h40 := layer_step_sound 39 (2 ^ 152) bB_39 (2 ^ 128) bB_40 (by decide) qT_39 pref_39 B_39 R_39 B_40 chk_39 h39
  have h41 := layer_step_sound 40 (2 ^ 156) bB_40 (2 ^ 132) bB_41 (by decide) qT_40 pref_40 B_40 R_40 B_41 chk_40 h40
  have h42 := layer_step_sound 41 (2 ^ 156) bB_41 (2 ^ 132) bB_42 (by decide) qT_41 pref_41 B_41 R_41 B_42 chk_41 h41
  have h43 := layer_step_sound 42 (2 ^ 160) bB_42 (2 ^ 136) bB_43 (by decide) qT_42 pref_42 B_42 R_42 B_43 chk_42 h42
  have h44 := layer_step_sound 43 (2 ^ 164) bB_43 (2 ^ 140) bB_44 (by decide) qT_43 pref_43 B_43 R_43 B_44 chk_43 h43
  have h45 := layer_step_sound 44 (2 ^ 164) bB_44 (2 ^ 140) bB_45 (by decide) qT_44 pref_44 B_44 R_44 B_45 chk_44 h44
  have h46 := layer_step_sound 45 (2 ^ 168) bB_45 (2 ^ 144) bB_46 (by decide) qT_45 pref_45 B_45 R_45 B_46 chk_45 h45
  have h47 := layer_step_sound 46 (2 ^ 172) bB_46 (2 ^ 148) bB_47 (by decide) qT_46 pref_46 B_46 R_46 B_47 chk_46 h46
  have h48 := layer_step_sound 47 (2 ^ 172) bB_47 (2 ^ 148) bB_48 (by decide) qT_47 pref_47 B_47 R_47 B_48 chk_47 h47
  have h49 := layer_step_sound 48 (2 ^ 176) bB_48 (2 ^ 152) bB_49 (by decide) qT_48 pref_48 B_48 R_48 B_49 chk_48 h48
  have h50 := layer_step_sound 49 (2 ^ 180) bB_49 (2 ^ 156) bB_50 (by decide) qT_49 pref_49 B_49 R_49 B_50 chk_49 h49
  exact final_empty_false 50 bB_50 B_50 (fun _ => rfl) h50
