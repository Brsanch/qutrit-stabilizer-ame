import QeccFarkas.Core

/-!
# Farkas Certificate 02: `u1_rT8_s0_hrx`

- Source: `results/certificates/farkas_11_2_5.json.gz` (SHA-256 `14d13609441adac446231686fdfa8e9a811f8d8fe6d180d6152463e90f0a89a4`)
- LP kind: `s0_hrx`, `n_vars = 11`, active eqs = `6/20`, active ubs = `1/61`
- Common denominator cleared: `D_act = 6718464`
- Kernel arithmetic ops: `84`
-/

namespace QeccFarkas.Cert02_u1_rT8_s0_hrx

/-- Active equality constraints `(row, rhs)` cleared by `D_act`. -/
def eqs : List (List Int × Int) := [
  -- orig eq row 0
  ([6718464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 6718464),
  -- orig eq row 5
  ([(-6717440), 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024, 1024], 0),
  -- orig eq row 7
  ([81920, (-6645760), 63488, 54272, 45056, 35840, 26624, 17408, 8192, (-1024), (-10240)], 0),
  -- orig eq row 9
  ([2949120, 2285568, (-5013504), 1207296, 792576, 460800, 211968, 46080, (-36864), (-36864), 46080], 0),
  -- orig eq row 11
  ([62914560, 41680896, 25755648, 7673856, 6844416, 2365440, 208896, (-371712), (-122880), 208896, (-122880)], 0),
  -- orig eq row 13
  ([880803840, 484442112, 236716032, 95821824, 19955712, 906240, (-3130368), (-365568), 989184, (-559104), 215040], 0)
]

/-- Active upper-bound inequality constraints `(row, rhs)` cleared by `D_act`. -/
def ubs : List (List Int × Int) := [
  -- orig ub row 13
  ([(-122880), 54528, (-23808), 10176, (-4224), 1680, (-624), 204, (-48), (-3), 15], 0)
]

/-- Dual multipliers for active equality rows (verbatim from archived JSON). -/
def yEq : List Int := [(-240), 570, 291, 109, 37, 7]

/-- Nonnegative dual multipliers for active inequality rows (verbatim from archived JSON). -/
def yUb : List Int := [27648]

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

end QeccFarkas.Cert02_u1_rT8_s0_hrx
