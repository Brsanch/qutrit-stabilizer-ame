import QeccFarkas.Core
import QeccFarkas.Cert00_u1_truncated_10_2_5_slr
import QeccFarkas.Cert01_u_ge7_A1_to_A6_zero

/-!
# End-to-End Pure Lean 4 Krawtchouk & Rains Shadow LP Formalization (`q = 3`)

Eliminates the Python-encoder TCB gap for the 1D Shor–Laflamme + Rains shadow
LPs (`Cert00`: `[[10, 2, 5]]_3` truncated SLR; `Cert01`: `[[11, 2, 5]]_3` with
`A_1 = ... = A_6 = 0`).

Directly from the exact polynomial definitions (Lai arXiv:2610.37894 Eq. 47):
  - MacWilliams Krawtchouk: `K[j][r] = [y^j] (1 + 8y)^{n-r} (1 - y)^r`
  - Qutrit Rains shadow:    `2^n * S[j][r] = 2^{n-r} * [y^j] (1 + 8y)^{n-r} (y - 1)^r`
cleared by the exact common denominator `D = 3^{n-k} * 2^n`, we prove via kernel
`decide` (zero `native_decide`, zero `sorry`, axioms `[propext, Quot.sound]` only)
that no nonnegative rational (or integer) weight enumerator `A_0, ..., A_n`
satisfies the mathematical LP.
-/

namespace QeccFarkas.Krawtchouk

/-- Add two integer polynomials (ascending degree order, zero-padded). -/
def polyAdd : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

/-- Multiply an integer polynomial by a scalar. -/
def polyScale (c : Int) (p : List Int) : List Int :=
  p.map (fun a => c * a)

/-- Multiply two integer polynomials. -/
def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => polyAdd (polyScale a bs) (0 :: polyMul as bs)

/-- Integer polynomial exponentiation `p^e`. -/
def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | e + 1 => polyMul p (polyPow p e)

/-- Extract coefficient `j` (0 if out of range). -/
def polyCoeff : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, j + 1 => polyCoeff as j

/-- Column `r` polynomial for qutrit MacWilliams Krawtchouk `(1 + 8y)^{n-r} (1 - y)^r`. -/
def mwColPoly (n r : Nat) : List Int :=
  polyMul (polyPow [1, 8] (n - r)) (polyPow [1, -1] r)

/-- Column `r` polynomial for `2^n`-scaled qutrit Rains shadow
    `2^{n-r} * (1 + 8y)^{n-r} * (-1 + y)^r`. -/
def shColPolyScaled (n r : Nat) : List Int :=
  polyScale ((2 : Int) ^ (n - r)) (polyMul (polyPow [1, 8] (n - r)) (polyPow [-1, 1] r))

/-- Unit vector of length `len` with `v` at index `idx` and `0` elsewhere. -/
def unitRow (len idx : Nat) (v : Int) : List Int :=
  (List.range len).map (fun i => if i == idx then v else 0)

/-- Exact integer-cleared 1D Shor–Laflamme + Rains shadow LP for qutrit `[[n, k, d]]_3`
    with optional `zeroWeights`, cleared by `D = 3^{n-k} * 2^n`. -/
def slr1dLP (n k d : Nat) (zeroWeights : List Nat) :
    List (List Int × Int) × List (List Int × Int) :=
  let nVars := n + 1
  let dPow2 : Int := (2 : Int) ^ n
  let dPow3 : Int := (3 : Int) ^ (n - k)
  let D : Int := dPow3 * dPow2
  let mwCols := (List.range nVars).map (mwColPoly n)
  let shCols := (List.range nVars).map (shColPolyScaled n)
  let eqOrigin : List Int × Int := (unitRow nVars 0 D, D)
  let eqTotal : List Int × Int := (List.replicate nVars D, D * dPow3)
  let eqZeros : List (List Int × Int) :=
    zeroWeights.map (fun w => (unitRow nVars w D, 0))
  let mwRow (j : Nat) : List Int :=
    (List.range nVars).map (fun r =>
      let kjr := polyCoeff (mwCols.getD r []) j
      let base := kjr * dPow2
      if r == j then base - D else base)
  let shNegRow (j : Nat) : List Int :=
    (List.range nVars).map (fun r =>
      -(polyCoeff (shCols.getD r []) j))
  let eqMw : List (List Int × Int) :=
    (List.range d).map (fun j => (mwRow j, 0))
  let ubPairs : List (List Int × Int) :=
    (List.range nVars).flatMap (fun j =>
      if j < d then
        [(shNegRow j, 0)]
      else
        [((mwRow j).map (fun v => -v), 0), (shNegRow j, 0)])
  ([eqOrigin, eqTotal] ++ eqZeros ++ eqMw, ubPairs)

/-- Scale a constraint `(row, rhs)` by a positive integer `s`. -/
def scaleConstraint (s : Int) (c : List Int × Int) : List Int × Int :=
  (c.1.map (fun a => s * a), s * c.2)

/-- Boolean membership check for all elements of `sub` inside `sup`. -/
def allMem [BEq α] (sub sup : List α) : Bool :=
  sub.all (fun c => sup.contains c)

theorem evalRowFrom_map_mul (j : Nat) (s : Int) (row : List Int) (x : Nat → Int) :
    evalRowFrom j (row.map (fun a => s * a)) x = s * evalRowFrom j row x := by
  induction row generalizing j with
  | nil => simp [evalRowFrom]
  | cons a as ih =>
    simp only [List.map_cons, evalRowFrom]
    rw [ih (j + 1), Int.mul_add, Int.mul_assoc]

theorem evalRow_map_mul (s : Int) (row : List Int) (x : Nat → Int) :
    evalRow (row.map (fun a => s * a)) x = s * evalRow row x :=
  evalRowFrom_map_mul 0 s row x

theorem mem_of_allMem [BEq α] [LawfulBEq α] {sub sup : List α}
    (h : allMem sub sup = true) {c : α} (hc : c ∈ sub) : c ∈ sup := by
  simp only [allMem, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  exact h c hc

/-- Pull back satisfaction of `sup` along a positive-integer scaling `s > 0` to `sub`. -/
theorem eq_of_scaled_subset {s : Int} (hs : 0 < s)
    {sub sup : List (List Int × Int)}
    (hsub : allMem (sub.map (scaleConstraint s)) sup = true)
    (q : Int) (x : Nat → Int)
    (hsup : ∀ c ∈ sup, evalRow c.1 x = q * c.2) :
    ∀ c ∈ sub, evalRow c.1 x = q * c.2 := by
  intro c hc
  have hmem : scaleConstraint s c ∈ sup :=
    mem_of_allMem hsub (List.mem_map_of_mem hc)
  have hsc := hsup (scaleConstraint s c) hmem
  simp only [scaleConstraint, evalRow_map_mul] at hsc
  have h1 : s * evalRow c.1 x = s * (q * c.2) := by
    have hr : q * (s * c.2) = s * (q * c.2) := by
      rw [← Int.mul_assoc, Int.mul_comm q s, Int.mul_assoc]
    rw [hsc, hr]
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hs) h1

theorem ub_of_scaled_subset {s : Int} (hs : 0 < s)
    {sub sup : List (List Int × Int)}
    (hsub : allMem (sub.map (scaleConstraint s)) sup = true)
    (q : Int) (x : Nat → Int)
    (hsup : ∀ c ∈ sup, evalRow c.1 x ≤ q * c.2) :
    ∀ c ∈ sub, evalRow c.1 x ≤ q * c.2 := by
  intro c hc
  have hmem : scaleConstraint s c ∈ sup :=
    mem_of_allMem hsub (List.mem_map_of_mem hc)
  have hsc := hsup (scaleConstraint s c) hmem
  simp only [scaleConstraint, evalRow_map_mul] at hsc
  have h1 : s * evalRow c.1 x ≤ s * (q * c.2) := by
    have hr : q * (s * c.2) = s * (q * c.2) := by
      rw [← Int.mul_assoc, Int.mul_comm q s, Int.mul_assoc]
    omega
  exact Int.le_of_mul_le_mul_left h1 hs

-- ---------------------------------------------------------------------------
-- End-to-End Theorems (Zero Python-Encoder TCB)
-- ---------------------------------------------------------------------------

theorem cert00_eqs_sound :
    allMem (Cert00_u1_truncated_10_2_5_slr.eqs.map (scaleConstraint 2)) (slr1dLP 10 2 5 []).1 = true := by
  decide

theorem cert00_ubs_sound :
    allMem (Cert00_u1_truncated_10_2_5_slr.ubs.map (scaleConstraint 2)) (slr1dLP 10 2 5 []).2 = true := by
  decide

/-- **End-to-End Theorem (`[[10, 2, 5]]_3` SLR+Shadow Infeasibility):**
No nonnegative rational weight enumerator `A / q` (`q > 0`) satisfies the exact
mathematical Shor–Laflamme + Rains shadow LP for `[[10, 2, 5]]_3`. -/
theorem slr_10_2_5_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (slr1dLP 10 2 5 []).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (slr1dLP 10 2 5 []).2, evalRow c.1 x ≤ q * c.2) : False :=
  Cert00_u1_truncated_10_2_5_slr.infeasible q hq x hx
    (eq_of_scaled_subset (by decide) cert00_eqs_sound q x heq)
    (ub_of_scaled_subset (by decide) cert00_ubs_sound q x hub)

theorem cert01_eqs_sound :
    allMem (Cert01_u_ge7_A1_to_A6_zero.eqs.map (scaleConstraint 1)) (slr1dLP 11 2 5 [1, 2, 3, 4, 5, 6]).1 = true := by
  decide

theorem cert01_ubs_sound :
    allMem (Cert01_u_ge7_A1_to_A6_zero.ubs.map (scaleConstraint 1)) (slr1dLP 11 2 5 [1, 2, 3, 4, 5, 6]).2 = true := by
  decide

/-- **End-to-End Theorem (`[[11, 2, 5]]_3`, `u ≥ 7` SLR+Shadow Infeasibility):**
No nonnegative rational weight enumerator `A / q` (`q > 0`) with `A_1 = ... = A_6 = 0`
satisfies the exact mathematical Shor–Laflamme + Rains shadow LP for `[[11, 2, 5]]_3`. -/
theorem slr_11_2_5_u_ge7_infeasible
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (slr1dLP 11 2 5 [1, 2, 3, 4, 5, 6]).1, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (slr1dLP 11 2 5 [1, 2, 3, 4, 5, 6]).2, evalRow c.1 x ≤ q * c.2) : False :=
  Cert01_u_ge7_A1_to_A6_zero.infeasible q hq x hx
    (eq_of_scaled_subset (by decide) cert01_eqs_sound q x heq)
    (ub_of_scaled_subset (by decide) cert01_ubs_sound q x hub)

end QeccFarkas.Krawtchouk
