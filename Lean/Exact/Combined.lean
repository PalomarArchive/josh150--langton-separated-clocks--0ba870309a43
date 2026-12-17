module

public import Closed
public import Transfer
public import ExactOdd

@[expose] public section
noncomputable section
namespace Nonlinear
open Finset
open R4.Prices

theorem exact_odd (word : Fin 2 → Bool) (hw : word 0 ≠ word 1) (v : Bool) (k : ℕ) :
    let n := 2*k+1
    let price := Ant.oddHead k + Ant.oddField k
    optimum word v n = ENNReal.ofReal price ∧
    (∀ B : ℝ, (∃ J F, legal word v n J F ∧ fits v n J F B) ↔ price ≤ B) ∧
    ∀ H B : ℝ, (∃ J F, legal word v n J F ∧ headFits v n J H ∧ fieldFits F B) ↔
      Ant.oddHead k ≤ H ∧ Ant.oddField k ≤ B := by
  simp only [same_optimum, total_budgets, binary_budgets]
  exact R4.Odd.exactOdd word hw v k

private theorem site_lb {word : Fin 2 → Bool} (hw : word 0 ≠ word 1)
    {k : ℕ} {v : Bool} (C : Ant.Tables 2) (ht : Ant.legal word v (2*k+1) C) :
    Ant.oddField k ≤ Ant.siteRange C (2*k+1) := by
  cases k with
  | zero =>
    have h : Ant.oddField 0 = 0 := by norm_num [Ant.oddField,Ant.oddSum,sum_range_succ]
    rw [h]
    exact sum_nonneg fun i _ => abs_nonneg _
  | succ k =>
    rw [← R4.Odd.fieldFormula]
    rw [Nat.mul_succ] at ht ⊢
    have g := R4.valid_iff.mp ((Ant.legal_iff C).mp ht)
    exact R4.Odd.fieldLower (k := k) hw g

theorem odd_rigid {word : Fin 2 → Bool} (hw : word 0 ≠ word 1)
    {k : ℕ} {v : Bool} {J : Head} {F : Field 2 (2*k+1)}
    (hf : legal word v (2*k+1) J F)
    (tight : fits v (2*k+1) J F (Ant.oddHead k + Ant.oddField k) ∨
      fieldFits F (Ant.oddField k)) :
    ∃ c : ℝ, ∀ p, F p = c + expand (2*k+1) (compress J F) p := by
  let C := compress J F
  have ht := compress_legal hf
  have site := site_lb hw C ht
  apply binary_rigid
  intro p q
  have small : F p ≤ F q + Ant.oddField k := by
    rcases tight with h|h
    · let B := Ant.oddHead k + Ant.oddField k - F p + F q
      have hh : Ant.headFits C v (2*k+1) B := by
        intro x y hi d hd u t hu e he
        change J x y d ≤ J u t e + B
        unfold B
        linarith only [h x y hi d hd p u t hu e he q]
      have le : Ant.oddHead k ≤ B :=
        (((R4.Odd.exactOdd word hw v k).2.2 _ _).mp ⟨C,ht,hh,le_refl (Ant.siteRange C _)⟩).1
      unfold B at le
      linarith only [le]
    · exact h p q
  exact small.trans (add_le_add_right site _)

#print axioms R4.Prices.evenClosed
#print axioms R4.Prices.oddPrices
#print axioms exact_odd
#print axioms odd_rigid
#print axioms exact_even
#print axioms exact_rigid
end Nonlinear
