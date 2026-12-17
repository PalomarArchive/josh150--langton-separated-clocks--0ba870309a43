module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Int.Interval

@[expose] public section
/-!
# Optimal separated clocks for cyclic Langton ants

A cell carries a position in a cyclic word of turns. True means right.
An internal move reads that position, turns, advances the old cell's
position and walks one unit. Fix the parity class of incoming headings.
The pose score and a single arbitrary real function of the entire coloring
must together gain at least one on every internal move. We minimize the
range over all allowed poses and all colorings, including terminal states.
This measures a certificate, not the escape time from a particular board.
-/
noncomputable section
namespace Ant
open Finset

/-- The four possible incoming directions. -/
inductive Compass where
  | north | east | south | west
open Compass

/-- Rotate clockwise for true and counterclockwise for false. -/
def turn : Compass → Bool → Compass
  | north, true => east | east, true => south | south, true => west | west, true => north
  | north, false => west | west, false => south | south, false => east | east, false => north

/-- Advance one unit in the chosen direction. -/
def walk (x y : ℤ) : Compass → ℤ × ℤ
  | north => (x,y+1) | east => (x+1,y) | south => (x,y-1) | west => (x-1,y)

/-- Test for a vertical heading. -/
def axis : Compass → Bool
  | north | south => true
  | _ => false

/-- Choose the arrival axis by checkerboard parity, reversing it on odd cells. -/
def allowed (evenVertical : Bool) (x y : ℤ) (d : Compass) : Prop :=
  axis d = (if (x+y)%2 = 0 then evenVertical else !evenVertical)

/-- The n by n lattice square with both coordinates from zero through n minus one. -/
def square (n : ℕ) : Finset (ℤ × ℤ) := Ico 0 (n:ℤ) ×ˢ Ico 0 (n:ℤ)

variable {m : ℕ}

/-- Increment a phase cyclically modulo the word length. -/
def successor (i : Fin m) : Fin m :=
  if h : i.val+1 < m then ⟨i.val+1,h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

/-- Proportion of positions bearing the given turn. -/
def fraction (word : Fin m → Bool) (l : Bool) : ℝ :=
  ((univ.filter fun i => word i = l).card : ℝ) / m

/-- The weighted central binomial sum used for both side parities. -/
def oddSum (k : ℕ) : ℝ := ∑ r ∈ range (k+1), (4:ℝ)^r * (k.choose r : ℝ)^2
end Ant

open Function
namespace Nonlinear
open Ant
open scoped ENNReal

/-- A real pose score, used only on admissible poses. -/
abbrev Head := ℤ → ℤ → Compass → ℝ
/-- An independent word position for every cell of the square. -/
abbrev Coloring (m n : ℕ) := ↥(square n) → Fin m
/-- An arbitrary real score of the whole coloring. -/
abbrev Field (m n : ℕ) := Coloring m n → ℝ

variable {m n : ℕ} {v : Bool} {w : Fin m → Bool} {J : Head} {F : Field m n} {B : ℝ}

/-- Each internal transition increases the score by at least one. -/
def legal (w : Fin m → Bool) (v : Bool) (n : ℕ) (J : Head) (F : Field m n) :=
  ∀ x y, ∀ h : (x,y) ∈ square n, ∀ d, allowed v x y d → ∀ p : Coloring m n,
    let z : ↥(square n) := ⟨(x,y), h⟩
    let e := turn d (w (p z))
    let t := walk x y e
    t ∈ square n → J x y d + F p + 1 ≤
      J t.1 t.2 e + F (update p z (successor (p z)))

/-- Every ordered score difference is at most the specified budget. -/
def fits (v : Bool) (n : ℕ) (J : Head) (F : Field m n) (B : ℝ) :=
  ∀ x y, (x,y) ∈ square n → ∀ d, allowed v x y d → ∀ p,
  ∀ u t, (u,t) ∈ square n → ∀ e, allowed v u t e → ∀ q,
    J x y d + F p ≤ J u t e + F q + B

/-- The range of the board term alone is at most B. -/
def fieldFits (F : Field m n) (B : ℝ) := ∀ p q, F p ≤ F q + B

/-- The range of the pose term alone is at most H. -/
def headFits (v : Bool) (n : ℕ) (J : Head) (H : ℝ) :=
  ∀ x y, (x,y) ∈ square n → ∀ d, allowed v x y d →
  ∀ u t, (u,t) ∈ square n → ∀ e, allowed v u t e →
    J x y d ≤ J u t e + H

/-- Infimum of feasible total budgets, with infinity for infeasibility. -/
def optimum (w : Fin m → Bool) (v : Bool) (n : ℕ) : ℝ≥0∞ :=
  ⨅ B : ℝ, ⨅ _ : ∃ J F, legal w v n J F ∧ fits v n J F B, ENNReal.ofReal B

end Nonlinear

namespace Heterogeneous
open Function
variable {Q A : Type} {B : A → Type} [DecidableEq A]

/-- The dependent product of the register alphabets. -/
abbrev Mem (B : A → Type) := (z : A) → B z
variable (rule : Q → (z : A) → B z → Q → B z → Prop) (J : Q → ℝ)

/-- Every listed rule must gain a unit in every background memory. -/
def valid (F : Mem B → ℝ) :=
  ∀ q z i r j, rule q z i r j → ∀ p : Mem B,
    J q + F (update p z i) + 1 ≤ J r + F (update p z j)

end Heterogeneous

namespace Rigidity
open Finset Function
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]

/-- An arc from i to j of weight c requires an increase of at least c. -/
abbrev Graph (B : Type) := B → B → ℝ → Prop
/-- Reverse all arcs without changing their weights. -/
def rev (G : Graph B) : Graph B := fun i j => G j i
/-- All arc inequalities hold. -/
def ok (G : Graph B) (f : B → ℝ) :=
  ∀ i j c, G i j c → c ≤ f j - f i
/-- A feasible local potential with nonnegative entries. -/
def good (G : Graph B) (f : B → ℝ) := ok G f ∧ ∀ i, 0 ≤ f i

/-- Pointwise infimum of nonnegative feasible potentials. -/
def low (G : Graph B) (i : B) := sInf {r | ∃ f, good G f ∧ f i = r}
/-- At least one local potential satisfies all constraints. -/
def feasible (G : Graph B) := ∃ f, ok G f
omit [Fintype B] [Nonempty B] in
/-- A symbol maximizing the lower envelope. -/
def peak (G : Graph B) := Classical.choose (exists_max_image univ (low G) univ_nonempty)
/-- Local price, the largest entry in the lower envelope. -/
def D (G : Graph B) := low G (peak G)
/-- Upper envelope obtained by reversing arcs and subtracting from the price. -/
def high (G : Graph B) (i : B) := D G - low (rev G) i
/-- At every site every one-coordinate slice satisfies its local graph. -/
def legal (E : A → Graph B) (F : (A → B) → ℝ) :=
  ∀ z p, ok (E z) (fun i => F (update p z i))
/-- All field differences are bounded by the sum of the local prices. -/
def fits (E : A → Graph B) (F : (A → B) → ℝ) :=
  ∀ p q, F p ≤ F q + ∑ z, D (E z)
/-- Sum of one score per register. -/
def total (f : A → B → ℝ) (p : A → B) := ∑ z, f z (p z)
/-- Sum of local tables up to a constant offset. -/
def additive (F : (A → B) → ℝ) := ∃ c f, ∀ p, F p = c + total f p
/-- The lower and upper envelopes agree everywhere. -/
def pinned (G : Graph B) := ∀ i, low G i = high G i
/-- Every feasible potential has the same pairwise differences. -/
def forced (G : Graph B) := ∀ f, ok G f → ∀ i j, f j - f i = low G j - low G i
/-- At most one site has variable pairwise differences. -/
def uniqueShape (E : A → Graph B) :=
  ∀ z u, ¬ forced (E z) → ¬ forced (E u) → z = u

end Rigidity

namespace AntClock
open Ant Nonlinear

/-- For each mixed cyclic word there are positive constants uniform in
the parity class and all side lengths at least six. Finiteness is explicit
because converting infinity to a real would give zero. -/
theorem growth {m : ℕ} (w : Fin m → Bool) (hr : ∃ i, w i = true) (hl : ∃ i, w i = false) :
    (∀ v n, Nonlinear.optimum w v n < ⊤) ∧
    (let L := Real.sqrt (1 + 2 / (fraction w true * fraction w false))
     ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (v : Bool) (n : ℕ), 6 ≤ n →
       a * (L ^ n / Real.sqrt n) ≤ (Nonlinear.optimum w v n).toReal ∧
       (Nonlinear.optimum w v n).toReal ≤ b * (L ^ n / Real.sqrt n)) := by
  sorry

/-- Sharp simultaneous budgets for every positive side n+1. The first
case is odd, the second even. The two lower bounds are attained together. -/
theorem binary (w : Fin 2 → Bool) (hw : w 0 ≠ w 1) (v : Bool) (n : ℕ) (H B : ℝ) :
    (∃ J F, Nonlinear.legal w v (n+1) J F ∧ Nonlinear.headFits v (n+1) J H ∧
      fieldFits F B) ↔
    let k := n / 2
    if n % 2 = 0 then
      2 * (oddSum k - 1) ≤ H ∧ oddSum (k+1) - 1 - 4 * ((k:ℝ)+1)^2 ≤ B
    else
      oddSum (k+1) - oddSum k - 2 ≤ H ∧
      (oddSum (k+2) - oddSum (k+1))/2 - 1 - (2*(k:ℝ)+3)^2 ≤ B := by
  sorry

/-- A rule inspects and changes just one finite register and is enabled
in every background context. With control scores fixed, local tables suffice
without increasing the range of an arbitrary memory score. -/
theorem registers {Q A : Type} {B : A → Type} [Fintype A] [DecidableEq A]
    [∀ z, Fintype (B z)] [∀ z, Nonempty (B z)]
    (rule : Q → (z : A) → B z → Q → B z → Prop) (J : Q → ℝ)
    (F : Heterogeneous.Mem B → ℝ) (h : Heterogeneous.valid rule J F) :
    ∃ f : ∀ z, B z → ℝ, Heterogeneous.valid rule J (fun p => ∑ z, f z (p z)) ∧
      ∃ x y, ∀ p q : Heterogeneous.Mem B,
        (∑ z, f z (p z)) - (∑ z, f z (q z)) ≤ F x - F y := by
  sorry

/-- For feasible local graph constraints over a common alphabet, the
minimum global range is the sum of local prices. All minimizers are
additive precisely when every site is pinned or at most one site admits
more than one local shape. -/
theorem rigidity {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]
    (E : A → Rigidity.Graph B) (h : ∀ z, Rigidity.feasible (E z)) :
    (∃ F, Rigidity.legal E F ∧ Rigidity.fits E F) ∧
    (∀ F, Rigidity.legal E F → ∃ p q, F q + ∑ z, Rigidity.D (E z) ≤ F p) ∧
    ((∀ F, Rigidity.legal E F → Rigidity.fits E F → Rigidity.additive F) ↔
      (∀ z, Rigidity.pinned (E z)) ∨ Rigidity.uniqueShape E) := by
  sorry

end AntClock
