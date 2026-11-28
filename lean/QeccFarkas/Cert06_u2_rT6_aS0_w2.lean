import QeccFarkas.Core

/-!
# Farkas Certificate 06: `u2_rT6_aS0_w2`

- Source: `results/certificates/farkas_11_2_5.json.gz` (SHA-256 `14d13609441adac446231686fdfa8e9a811f8d8fe6d180d6152463e90f0a89a4`)
- LP kind: `s0_hrx`, `n_vars = 30`, active eqs = `5/40`, active ubs = `1/119`
- Common denominator cleared: `D_act = 19683`
- Kernel arithmetic ops: `186`
-/

namespace QeccFarkas.Cert06_u2_rT6_aS0_w2

/-- Active equality constraints `(row, rhs)` cleared by `D_act`. -/
def eqs : List (List Int × Int) := [
  -- orig eq row 11
  ([1, (-19680), 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3], 0),
  -- orig eq row 16
  ([72, 216, 216, 63, (-19494), 189, 54, 162, 162, 45, 135, 135, 36, 108, 108, 27, 81, 81, 18, 54, 54, 9, 27, 27, 0, 0, 0, (-9), (-27), (-27)], 0),
  -- orig eq row 21
  ([2304, 6912, 6912, 1728, 5184, 5184, 1233, (-15984), 3699, 819, 2457, 2457, 486, 1458, 1458, 234, 702, 702, 63, 189, 189, (-27), (-81), (-81), (-36), (-108), (-108), 36, 108, 108], 0),
  -- orig eq row 25
  ([43008, 129024, 129024, 26880, 80640, 80640, 15288, 45864, 45864, 7503, 2826, 22509, 2796, 8388, 8388, 438, 1314, 1314, (-300), (-900), (-900), (-147), (-441), (-441), 168, 504, 504, (-84), (-252), (-252)], 0),
  -- orig eq row 29
  ([516096, 1548288, 1548288, 258048, 774144, 774144, 108864, 326592, 326592, 33552, 100656, 100656, 3681, (-8640), 11043, (-2619), (-7857), (-7857), (-657), (-1971), (-1971), 819, 2457, 2457, (-378), (-1134), (-1134), 126, 378, 378], 0)
]

/-- Active upper-bound inequality constraints `(row, rhs)` cleared by `D_act`. -/
def ubs : List (List Int × Int) := [
  -- orig ub row 0
  ([0, 0, 0, 0, 0, 0, 0, (-19683), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (-19683))
]

/-- Dual multipliers for active equality rows (verbatim from archived JSON). -/
def yEq : List Int := [126, 56, 21, 6, 1]

/-- Nonnegative dual multipliers for active inequality rows (verbatim from archived JSON). -/
def yUb : List Int := [14]

/-- Kernel `decide` verification of the exact integer Farkas dual. -/
theorem cert_ok : checkFarkas eqs ubs yEq yUb = true := by
  decide

/-- Rational LP infeasibility for this case (no `q > 0`, `x ≥ 0` satisfies the system). -/
theorem infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ eqs, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ ubs, evalRow c.1 x ≤ q * c.2) : False :=
  farkas_infeasible eqs ubs yEq yUb cert_ok q hq x hx heq hub

/-- Integer LP infeasibility corollary (`q = 1`). -/
theorem infeasible_int
    (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ eqs, evalRow c.1 x = c.2)
    (hub : ∀ c ∈ ubs, evalRow c.1 x ≤ c.2) : False :=
  farkas_infeasible_int eqs ubs yEq yUb cert_ok x hx heq hub

end QeccFarkas.Cert06_u2_rT6_aS0_w2
