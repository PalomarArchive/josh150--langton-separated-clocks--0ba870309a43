module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Int.Interval

@[expose] public section
/- Four explicit headings, a local transition table, and all score differences.
   No imports from the solution. -/
noncomputable section
namespace Ant
open scoped ENNReal
open Finset Filter

inductive Compass where
  | north | east | south | west
open Compass

def turn : Compass → Bool → Compass
  | north, true => east | east, true => south | south, true => west | west, true => north
  | north, false => west | west, false => south | south, false => east | east, false => north

def walk (x y : ℤ) : Compass → ℤ × ℤ
  | north => (x,y+1) | east => (x+1,y) | south => (x,y-1) | west => (x-1,y)

def axis : Compass → Bool
  | north | south => true
  | _ => false

def allowed (evenVertical : Bool) (x y : ℤ) (d : Compass) : Prop :=
  axis d = (if (x+y)%2 = 0 then evenVertical else !evenVertical)

def square (n : ℕ) : Finset (ℤ × ℤ) := Ico 0 (n:ℤ) ×ˢ Ico 0 (n:ℤ)

variable {m : ℕ}

def successor (i : Fin m) : Fin m :=
  if h : i.val+1 < m then ⟨i.val+1,h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

structure Tables (m : ℕ) where
  head : ℤ → ℤ → Compass → ℝ
  site : ℤ → ℤ → Fin m → ℝ

def legal (word : Fin m → Bool) (v : Bool) (n : ℕ) (T : Tables m) :=
  ∀ x y, (x,y) ∈ square n → ∀ d, allowed v x y d → ∀ i,
    let e := turn d (word i)
    let z := walk x y e
    z ∈ square n →
      T.head x y d + T.site x y i + 1 ≤ T.head z.1 z.2 e + T.site x y (successor i)

def total (T : Tables m) (n : ℕ) (x y : ℤ) (d : Compass) (p : ℤ × ℤ → Fin m) :=
  T.head x y d + ∑ z ∈ square n, T.site z.1 z.2 (p z)

def fits (T : Tables m) (v : Bool) (n : ℕ) (B : ℝ) :=
  ∀ x y, (x,y) ∈ square n → ∀ d, allowed v x y d → ∀ p,
  ∀ u t, (u,t) ∈ square n → ∀ e, allowed v u t e → ∀ q,
    total T n x y d p ≤ total T n u t e q + B

def optimum (word : Fin m → Bool) (v : Bool) (n : ℕ) : ℝ≥0∞ :=
  ⨅ B : ℝ, ⨅ _ : ∃ T, legal word v n T ∧ fits T v n B, ENNReal.ofReal B

def fraction (word : Fin m → Bool) (l : Bool) : ℝ :=
  ((univ.filter fun i => word i = l).card : ℝ) / m

def Claim : Prop :=
  ∀ {m : ℕ} (word : Fin m → Bool), (∃ i, word i = true) → (∃ i, word i = false) →
    ∀ v : Bool, ENNReal.ofReal (Real.sqrt (1 + 2/(fraction word true * fraction word false))) ≤
    liminf (fun n : ℕ => optimum word v n ^ ((n:ℝ)⁻¹)) atTop

end Ant

def Ant.FiniteClaim : Prop :=
  ∀ {m : ℕ} (word : Fin m → Bool), (∃ i, word i = true) → (∃ i, word i = false) →
    ∀ (v : Bool) (n : ℕ), Ant.optimum word v n < ⊤

-- Common constants for both checkerboard classes, for all n from 6 onwards.
def Ant.SharpClaim : Prop :=
  ∀ {m : ℕ} (word : Fin m → Bool), (∃ i, word i = true) → (∃ i, word i = false) →
    let L := Real.sqrt (1 + 2 / (Ant.fraction word true * Ant.fraction word false))
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (v : Bool) (n : ℕ), 6 ≤ n →
      a * (L ^ n / Real.sqrt n) ≤ (Ant.optimum word v n).toReal ∧
      (Ant.optimum word v n).toReal ≤ b * (L ^ n / Real.sqrt n)

namespace Ant
-- Combined source of the two certificates, counted from an outside corner.
def faces : ℕ → ℕ → ℕ
  | 0 => fun j => 3 + 2*j
  | i+1 => Nat.rec (faces i 0 + 2)
      (fun j z => z + faces i (j+1) + 3 * faces i j + 2)

-- Each index strictly below k occurs twice along that coordinate.
def folded (f : ℕ → ℕ) (k : ℕ) := f k + 2 * ∑ i ∈ Finset.range k, f i

def exactPrice (k : ℕ) : ℕ := 2 * folded (fun i => folded (faces i) k) k

-- Unit source at the corner gives the head part of the price.
def point : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | i+1 => Nat.rec 1 (fun j z => z + point i (j+1) + 3 * point i j)

def exactHead (k : ℕ) : ℕ := 2 * folded (fun i => folded (point i) k) k

def headFits (T : Tables 2) (v : Bool) (n : ℕ) (H : ℝ) :=
  ∀ x y, (x,y) ∈ square n → ∀ d, allowed v x y d →
  ∀ u t, (u,t) ∈ square n → ∀ e, allowed v u t e →
    T.head x y d ≤ T.head u t e + H

def siteRange (T : Tables 2) (n : ℕ) :=
  ∑ z ∈ square n, |T.site z.1 z.2 0 - T.site z.1 z.2 1|

def ExactClaim : Prop :=
  ∀ (word : Fin 2 → Bool), word 0 ≠ word 1 → ∀ (v : Bool) (k : ℕ),
    let n := 2*k+2
    let price : ℝ := exactPrice k
    optimum word v n = ENNReal.ofReal price ∧
    (∀ B : ℝ, (∃ T, legal word v n T ∧ fits T v n B) ↔ price ≤ B) ∧
    ∀ H F : ℝ, (∃ T, legal word v n T ∧ headFits T v n H ∧ siteRange T n ≤ F) ↔
      (exactHead k : ℝ) ≤ H ∧ price - exactHead k ≤ F
end Ant
