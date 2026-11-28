import QeccFarkas.HRx
import QeccFarkas.Cert17_u4_rT3
import QeccFarkas.Cert18_u4_rT4
import QeccFarkas.Cert19_u4_rT5
import QeccFarkas.Cert20_u4_rT6
import QeccFarkas.Cert21_u4_rT2_aS0_w1
import QeccFarkas.Cert22_u4_rT2_aS0_w2
import QeccFarkas.Cert23_u4_rT2_aS0_w3
import QeccFarkas.Cert24_u4_rT2_aS0_w4_ge6
import QeccFarkas.Cert25_u4_4b_cls49
import QeccFarkas.Cert26_u4_4b_cls40
import QeccFarkas.Cert27_u4_4b_cls46
import QeccFarkas.Cert28_u4_4b_cls43_54

namespace QeccFarkas.HRxSoundU4
open QeccFarkas
open QeccFarkas.Krawtchouk
open QeccFarkas.HRx

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert17_eqs_sound : allMem (Cert17_u4_rT3.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 3 none none false).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert17_ubs_sound : allMem (Cert17_u4_rT3.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 3 none none false).2 = true := by decide
theorem hrx_17_u4_rT3_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 3 none none false).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 3 none none false).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert17_u4_rT3.infeasible cert17_eqs_sound cert17_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert18_eqs_sound : allMem (Cert18_u4_rT4.eqs.map (scaleConstraint 1)) (buildS0HRxLP sys4Lit 11 2 5 4 4 none none false).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert18_ubs_sound : allMem (Cert18_u4_rT4.ubs.map (scaleConstraint 1)) (buildS0HRxLP sys4Lit 11 2 5 4 4 none none false).2 = true := by decide
theorem hrx_18_u4_rT4_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 4 none none false).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 4 none none false).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert18_u4_rT4.infeasible cert18_eqs_sound cert18_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert19_eqs_sound : allMem (Cert19_u4_rT5.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 5 none none false).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert19_ubs_sound : allMem (Cert19_u4_rT5.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 5 none none false).2 = true := by decide
theorem hrx_19_u4_rT5_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 5 none none false).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 5 none none false).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert19_u4_rT5.infeasible cert19_eqs_sound cert19_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert20_eqs_sound : allMem (Cert20_u4_rT6.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 6 none none false).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert20_ubs_sound : allMem (Cert20_u4_rT6.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 6 none none false).2 = true := by decide
theorem hrx_20_u4_rT6_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 6 none none false).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 6 none none false).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert20_u4_rT6.infeasible cert20_eqs_sound cert20_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert21_eqs_sound : allMem (Cert21_u4_rT2_aS0_w1.eqs.map (scaleConstraint 40310784)) (buildS0HRxLP sys4Lit 11 2 5 4 2 (some (1, 1)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert21_ubs_sound : allMem (Cert21_u4_rT2_aS0_w1.ubs.map (scaleConstraint 40310784)) (buildS0HRxLP sys4Lit 11 2 5 4 2 (some (1, 1)) none true).2 = true := by decide
theorem hrx_21_u4_rT2_aS0_w1_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 (some (1, 1)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 (some (1, 1)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert21_u4_rT2_aS0_w1.infeasible cert21_eqs_sound cert21_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert22_eqs_sound : allMem (Cert22_u4_rT2_aS0_w2.eqs.map (scaleConstraint 40310784)) (buildS0HRxLP sys4Lit 11 2 5 4 2 (some (2, 1)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert22_ubs_sound : allMem (Cert22_u4_rT2_aS0_w2.ubs.map (scaleConstraint 40310784)) (buildS0HRxLP sys4Lit 11 2 5 4 2 (some (2, 1)) none true).2 = true := by decide
theorem hrx_22_u4_rT2_aS0_w2_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 (some (2, 1)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 (some (2, 1)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert22_u4_rT2_aS0_w2.infeasible cert22_eqs_sound cert22_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert23_eqs_sound : allMem (Cert23_u4_rT2_aS0_w3.eqs.map (scaleConstraint 40310784)) (buildS0HRxLP sys4Lit 11 2 5 4 2 (some (3, 1)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert23_ubs_sound : allMem (Cert23_u4_rT2_aS0_w3.ubs.map (scaleConstraint 40310784)) (buildS0HRxLP sys4Lit 11 2 5 4 2 (some (3, 1)) none true).2 = true := by decide
theorem hrx_23_u4_rT2_aS0_w3_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 (some (3, 1)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 (some (3, 1)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert23_u4_rT2_aS0_w3.infeasible cert23_eqs_sound cert23_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert24_eqs_sound : allMem (Cert24_u4_rT2_aS0_w4_ge6.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 2 (some (4, 6)) none true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert24_ubs_sound : allMem (Cert24_u4_rT2_aS0_w4_ge6.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 2 (some (4, 6)) none true).2 = true := by decide
theorem hrx_24_u4_rT2_aS0_w4_ge6_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 (some (4, 6)) none true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 (some (4, 6)) none true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert24_u4_rT2_aS0_w4_ge6.infeasible cert24_eqs_sound cert24_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert25_eqs_sound : allMem (Cert25_u4_4b_cls49.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 2 none (some [1, 0, 0, 0, 2, 4, 2, 0]) true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert25_ubs_sound : allMem (Cert25_u4_4b_cls49.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 2 none (some [1, 0, 0, 0, 2, 4, 2, 0]) true).2 = true := by decide
theorem hrx_25_u4_4b_cls49_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 none (some [1, 0, 0, 0, 2, 4, 2, 0]) true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 none (some [1, 0, 0, 0, 2, 4, 2, 0]) true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert25_u4_4b_cls49.infeasible cert25_eqs_sound cert25_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert26_eqs_sound : allMem (Cert26_u4_4b_cls40.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 2 none (some [1, 0, 0, 0, 2, 6, 0, 0]) true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert26_ubs_sound : allMem (Cert26_u4_4b_cls40.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 2 none (some [1, 0, 0, 0, 2, 6, 0, 0]) true).2 = true := by decide
theorem hrx_26_u4_4b_cls40_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 none (some [1, 0, 0, 0, 2, 6, 0, 0]) true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 none (some [1, 0, 0, 0, 2, 6, 0, 0]) true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert26_u4_4b_cls40.infeasible cert26_eqs_sound cert26_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert27_eqs_sound : allMem (Cert27_u4_4b_cls46.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 2 none (some [1, 0, 0, 0, 4, 0, 4, 0]) true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert27_ubs_sound : allMem (Cert27_u4_4b_cls46.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 2 none (some [1, 0, 0, 0, 4, 0, 4, 0]) true).2 = true := by decide
theorem hrx_27_u4_4b_cls46_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 none (some [1, 0, 0, 0, 4, 0, 4, 0]) true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 none (some [1, 0, 0, 0, 4, 0, 4, 0]) true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert27_u4_4b_cls46.infeasible cert27_eqs_sound cert27_ubs_sound q hq x hx heq hub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert28_eqs_sound : allMem (Cert28_u4_4b_cls43_54.eqs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 2 none (some [1, 0, 0, 0, 4, 4, 0, 0]) true).1 = true := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert28_ubs_sound : allMem (Cert28_u4_4b_cls43_54.ubs.map (scaleConstraint 2048)) (buildS0HRxLP sys4Lit 11 2 5 4 2 none (some [1, 0, 0, 0, 4, 4, 0, 0]) true).2 = true := by decide
theorem hrx_28_u4_4b_cls43_54_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 none (some [1, 0, 0, 0, 4, 4, 0, 0]) true).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem 4) 11 2 5 4 2 none (some [1, 0, 0, 0, 4, 4, 0, 0]) true).2, evalRow c.1 x ≤ q * c.2) : False :=
  hrx_infeasible_of_cert hsys_u4 (by decide) Cert28_u4_4b_cls43_54.infeasible cert28_eqs_sound cert28_ubs_sound q hq x hx heq hub

end QeccFarkas.HRxSoundU4
