import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_ModSh_Sections
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
namespace OAI.NumberTheory.Transcendence

variable {S : Site}

namespace RingSh.ProjectionFallback

variable (R : RingSh S)

instance (priority := 10) (p : S.pt) : CommRing (R.self.stalk p) := R.instCommRing p
instance (priority := 10) : R.self.sheets.Additive := inferInstance
instance (priority := 10) : R.self.sheets.HasMul := inferInstance

instance (priority := 10) (p : S.pt) : CommRing (R.toAbSh.stalk p) := R.instCommRing p
instance (priority := 10) : R.toAbSh.sheets.Additive := inferInstance
instance (priority := 10) : R.toAbSh.sheets.HasMul := inferInstance

end RingSh.ProjectionFallback

namespace ModSh.ProjectionFallback

variable {R : RingSh S} (M : ModSh R)

instance (priority := 10) (p : S.pt) : AddCommGroup (M.toAbSh.stalk p) := M.instAddCommGroup p
instance (priority := 10) (p : S.pt) : Module (R p) (M.toAbSh.stalk p) := M.instModule p
instance (priority := 10) : M.toAbSh.sheets.Additive := inferInstance
instance (priority := 10) : R.sheets.HasSMul M.toAbSh.sheets := inferInstance

end ModSh.ProjectionFallback

end OAI.NumberTheory.Transcendence
