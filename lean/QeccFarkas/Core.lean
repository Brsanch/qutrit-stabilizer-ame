/-!
# Exact Integer / Rational Farkas Infeasibility Kernel

Pure Lean 4 core (zero Mathlib dependency, zero `native_decide`, zero `sorry`).
Proves the soundness of an exact integer Farkas certificate `(yEq, yUb)` for a
linear system over nonnegative rational vectors `x / q` (`q > 0`, `x j ≥ 0`):

  - For every `(row, b) ∈ eqs`:  `evalRow row x = q * b`
  - For every `(row, b) ∈ ubs`:  `evalRow row x ≤ q * b`

If `yUb ≥ 0`, `yEq · b_eq + yUb · b_ub < 0`, and every coordinate of
`yEq^T A_eq + yUb^T A_ub` is `≥ 0`, then no such `(q, x)` exists.
Setting `q = 1` gives exact integer infeasibility as an immediate corollary.
-/

namespace QeccFarkas

/-- Evaluate a dense integer row `row` against `x : Nat → Int` starting at index `j`. -/
def evalRowFrom (j : Nat) : List Int → (Nat → Int) → Int
  | [], _ => 0
  | a :: as, x => a * x j + evalRowFrom (j + 1) as x

/-- Evaluate a dense integer row `row` against `x : Nat → Int`. -/
def evalRow (row : List Int) (x : Nat → Int) : Int :=
  evalRowFrom 0 row x

/-- Pointwise `acc + y * row` on dense integer lists (zero-padded on the right). -/
def addScaled : List Int → Int → List Int → List Int
  | [], _, [] => []
  | [], y, a :: as => (y * a) :: addScaled [] y as
  | c :: cs, _, [] => c :: cs
  | c :: cs, y, a :: as => (c + y * a) :: addScaled cs y as

/-- Accumulate `acc + ∑ y_i * row_i`. -/
def combineRows : List (List Int × Int) → List Int → List Int → List Int
  | [], _, acc => acc
  | _, [], acc => acc
  | (row, _) :: rest, y :: ys, acc => combineRows rest ys (addScaled acc y row)

/-- Accumulate `acc + ∑ y_i * b_i`. -/
def combineRhs : List (List Int × Int) → List Int → Int → Int
  | [], _, acc => acc
  | _, [], acc => acc
  | (_, b) :: rest, y :: ys, acc => combineRhs rest ys (acc + y * b)

/-- Check that every integer in a list is nonnegative. -/
def allNonneg : List Int → Bool
  | [] => true
  | a :: as => decide (0 ≤ a) && allNonneg as

/-- Boolean Farkas certificate checker (evaluated directly by the Lean kernel via `decide`). -/
def checkFarkas (eqs ubs : List (List Int × Int)) (yEq yUb : List Int) : Bool :=
  allNonneg yUb &&
  decide (combineRhs ubs yUb (combineRhs eqs yEq 0) < 0) &&
  allNonneg (combineRows ubs yUb (combineRows eqs yEq []))

theorem evalRowFrom_addScaled (j : Nat) (acc row : List Int) (y : Int) (x : Nat → Int) :
    evalRowFrom j (addScaled acc y row) x = evalRowFrom j acc x + y * evalRowFrom j row x := by
  induction acc generalizing j row with
  | nil =>
    induction row generalizing j with
    | nil =>
      simp [addScaled, evalRowFrom]
    | cons a as ih =>
      simp only [addScaled, evalRowFrom]
      rw [ih (j + 1), Int.mul_add, Int.mul_assoc]
      simp [evalRowFrom]
  | cons c cs ih =>
    cases row with
    | nil =>
      simp [addScaled, evalRowFrom]
    | cons a as =>
      simp only [addScaled, evalRowFrom]
      rw [ih (j + 1) as]
      have h1 : (c + y * a) * x j = c * x j + y * (a * x j) := by
        rw [Int.add_mul, Int.mul_assoc]
      have h2 : y * (a * x j + evalRowFrom (j + 1) as x) =
          y * (a * x j) + y * evalRowFrom (j + 1) as x := by
        rw [Int.mul_add]
      rw [h1, h2]
      omega

theorem evalRow_addScaled (acc row : List Int) (y : Int) (x : Nat → Int) :
    evalRow (addScaled acc y row) x = evalRow acc x + y * evalRow row x :=
  evalRowFrom_addScaled 0 acc row y x

theorem evalRowFrom_nonneg (j : Nat) (row : List Int) (x : Nat → Int)
    (hrow : allNonneg row = true) (hx : ∀ k, 0 ≤ x k) :
    0 ≤ evalRowFrom j row x := by
  induction row generalizing j with
  | nil =>
    simp [evalRowFrom]
  | cons a as ih =>
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at hrow
    simp only [evalRowFrom]
    have ha : 0 ≤ a * x j := Int.mul_nonneg hrow.1 (hx j)
    have has : 0 ≤ evalRowFrom (j + 1) as x := ih (j + 1) hrow.2
    omega

theorem evalRow_nonneg (row : List Int) (x : Nat → Int)
    (hrow : allNonneg row = true) (hx : ∀ k, 0 ≤ x k) :
    0 ≤ evalRow row x :=
  evalRowFrom_nonneg 0 row x hrow hx

theorem evalRow_combineRows_eq
    (eqs : List (List Int × Int)) (ys : List Int) (acc : List Int) (racc : Int)
    (q : Int) (x : Nat → Int)
    (heq : ∀ c ∈ eqs, evalRow c.1 x = q * c.2) :
    evalRow (combineRows eqs ys acc) x - q * combineRhs eqs ys racc =
      evalRow acc x - q * racc := by
  induction eqs generalizing ys acc racc with
  | nil =>
    simp [combineRows, combineRhs]
  | cons c rest ih =>
    cases ys with
    | nil =>
      simp [combineRows, combineRhs]
    | cons y ys =>
      simp only [combineRows, combineRhs]
      have hc : evalRow c.1 x = q * c.2 := heq c (List.mem_cons_self)
      have hrest : ∀ c' ∈ rest, evalRow c'.1 x = q * c'.2 :=
        fun c' hmem => heq c' (List.mem_cons_of_mem c hmem)
      rw [ih ys (addScaled acc y c.1) (racc + y * c.2) hrest]
      rw [evalRow_addScaled, hc]
      have h1 : q * (racc + y * c.2) = q * racc + y * (q * c.2) := by
        rw [Int.mul_add]
        have hcomm : q * (y * c.2) = y * (q * c.2) := by
          rw [← Int.mul_assoc, Int.mul_comm q y, Int.mul_assoc]
        rw [hcomm]
      rw [h1]
      omega

theorem evalRow_combineRows_ub
    (ubs : List (List Int × Int)) (ys : List Int) (acc : List Int) (racc : Int)
    (q : Int) (x : Nat → Int)
    (hys : allNonneg ys = true)
    (hub : ∀ c ∈ ubs, evalRow c.1 x ≤ q * c.2) :
    evalRow (combineRows ubs ys acc) x - q * combineRhs ubs ys racc ≤
      evalRow acc x - q * racc := by
  induction ubs generalizing ys acc racc with
  | nil =>
    simp [combineRows, combineRhs]
  | cons c rest ih =>
    cases ys with
    | nil =>
      simp [combineRows, combineRhs]
    | cons y ys =>
      simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at hys
      simp only [combineRows, combineRhs]
      have hc : evalRow c.1 x ≤ q * c.2 := hub c (List.mem_cons_self)
      have hrest : ∀ c' ∈ rest, evalRow c'.1 x ≤ q * c'.2 :=
        fun c' hmem => hub c' (List.mem_cons_of_mem c hmem)
      have hstep : evalRow (combineRows rest ys (addScaled acc y c.1)) x -
          q * combineRhs rest ys (racc + y * c.2) ≤
          evalRow (addScaled acc y c.1) x - q * (racc + y * c.2) :=
        ih ys (addScaled acc y c.1) (racc + y * c.2) hys.2 hrest
      rw [evalRow_addScaled] at hstep
      have h1 : q * (racc + y * c.2) = q * racc + y * (q * c.2) := by
        rw [Int.mul_add]
        have hcomm : q * (y * c.2) = y * (q * c.2) := by
          rw [← Int.mul_assoc, Int.mul_comm q y, Int.mul_assoc]
        rw [hcomm]
      have hmul : y * evalRow c.1 x ≤ y * (q * c.2) :=
        Int.mul_le_mul_of_nonneg_left hc hys.1
      omega

/-- **Farkas' Lemma (rational infeasibility soundness).**
If `checkFarkas eqs ubs yEq yUb = true`, then there is no rational vector `x / q`
with `q > 0` and `x j ≥ 0` satisfying all equalities `eqs` and upper-bound inequalities `ubs`. -/
theorem farkas_infeasible
    (eqs ubs : List (List Int × Int)) (yEq yUb : List Int)
    (hcert : checkFarkas eqs ubs yEq yUb = true)
    (q : Int) (hq : 0 < q)
    (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ eqs, evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ ubs, evalRow c.1 x ≤ q * c.2) : False := by
  simp only [checkFarkas, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hyUb, hrhs⟩, hcols⟩
  have heq_comb := evalRow_combineRows_eq eqs yEq [] 0 q x heq
  have hub_comb := evalRow_combineRows_ub ubs yUb (combineRows eqs yEq []) (combineRhs eqs yEq 0) q x hyUb hub
  have hnonneg : 0 ≤ evalRow (combineRows ubs yUb (combineRows eqs yEq [])) x :=
    evalRow_nonneg _ x hcols hx
  have hzero : evalRow ([] : List Int) x - q * 0 = 0 := by
    simp [evalRow, evalRowFrom]
  have hneg : q * combineRhs ubs yUb (combineRhs eqs yEq 0) < 0 := by
    have hpos : 0 < q * (-combineRhs ubs yUb (combineRhs eqs yEq 0)) :=
      Int.mul_pos hq (by omega)
    rw [Int.mul_neg] at hpos
    omega
  omega

/-- **Corollary (integer infeasibility).** Setting `q = 1` rules out any nonnegative integer solution. -/
theorem farkas_infeasible_int
    (eqs ubs : List (List Int × Int)) (yEq yUb : List Int)
    (hcert : checkFarkas eqs ubs yEq yUb = true)
    (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ eqs, evalRow c.1 x = c.2)
    (hub : ∀ c ∈ ubs, evalRow c.1 x ≤ c.2) : False :=
  farkas_infeasible eqs ubs yEq yUb hcert 1 (by decide) x hx
    (fun c hc => by rw [Int.one_mul]; exact heq c hc)
    (fun c hc => by rw [Int.one_mul]; exact hub c hc)

end QeccFarkas
