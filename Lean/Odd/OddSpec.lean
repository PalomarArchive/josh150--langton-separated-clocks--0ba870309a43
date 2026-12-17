module

public import Specification

@[expose] public section
noncomputable section
namespace Ant
open Finset

def oddSum (k : ℕ) : ℝ := ∑ r ∈ range (k+1), (4:ℝ)^r * (k.choose r : ℝ)^2
def oddHead (k : ℕ) : ℝ := 2 * (oddSum k - 1)
def oddField (k : ℕ) : ℝ := oddSum (k+1) - 1 - 4 * ((k:ℝ)+1)^2

def ExactOddClaim : Prop :=
  ∀ (word : Fin 2 → Bool), word 0 ≠ word 1 → ∀ (v : Bool) (k : ℕ),
    let n := 2*k+1
    let price := oddHead k + oddField k
    optimum word v n = ENNReal.ofReal price ∧
    (∀ B : ℝ, (∃ T, legal word v n T ∧ fits T v n B) ↔ price ≤ B) ∧
    ∀ H F : ℝ, (∃ T, legal word v n T ∧ headFits T v n H ∧ siteRange T n ≤ F) ↔
      oddHead k ≤ H ∧ oddField k ≤ F
end Ant
