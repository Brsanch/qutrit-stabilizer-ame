import QeccFarkas.HRx
import QeccFarkas.Cert02_u1_rT8_s0_hrx

namespace QeccFarkas.HRxSoundU1
open QeccFarkas
open QeccFarkas.Krawtchouk
open QeccFarkas.HRx

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert02_eqs_sound : allMem (Cert02_u1_rT8_s0_hrx.eqs.map (scaleConstraint 6)) (buildS0HRxLP sys1Lit 11 2 5 1 8 none none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert02_ubs_sound : allMem (Cert02_u1_rT8_s0_hrx.ubs.map (scaleConstraint 6)) (buildS0HRxLP sys1Lit 11 2 5 1 8 none none true).2 = true := by decide
theorem hrx_02_u1_rT8_s0_hrx_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 1) 11 2 5 1 8 none none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 1) 11 2 5 1 8 none none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u1 (by decide) Cert02_u1_rT8_s0_hrx.infeasible cert02_eqs_sound cert02_ubs_sound q hq x hx heq hub

end QeccFarkas.HRxSoundU1
