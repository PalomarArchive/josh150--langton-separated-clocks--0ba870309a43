module

public import Nonlinear
public import Solution

@[expose] public section
/-! Transfer the four audited R4 statements. The component budget uses every
    pair of whole colorings, including for non-additive fields. -/
noncomputable section
namespace Nonlinear
open Finset Filter
open scoped ENNReal

theorem binary_field (T : Ant.Tables 2) (n : ℕ) (B : ℝ) :
    fieldFits (expand n T) B ↔ Ant.siteRange T n ≤ B := by
  let g (z : ↥(Ant.square n)) := T.site z.val.1 z.val.2
  have eq : Ant.siteRange T n = ∑ z, |g z 0 - g z 1| := by
    unfold Ant.siteRange
    rw [← sum_attach, attach_eq_univ]
  rw [eq]
  unfold fieldFits
  change (∀ p q : Coloring 2 n, (∑ z, g z (p z)) ≤ (∑ z, g z (q z)) + B) ↔ _
  constructor
  · intro h
    let p : Coloring 2 n := fun z => if g z 0 ≤ g z 1 then 1 else 0
    let q : Coloring 2 n := fun z => if g z 0 ≤ g z 1 then 0 else 1
    have a := sub_le_iff_le_add'.mpr (h p q)
    rw [← sum_sub_distrib] at a
    refine le_trans (le_of_eq (sum_congr rfl ?_)) a
    intro z _
    unfold p q
    split
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith)]
  · intro h p q
    rw [← sub_le_iff_le_add', ← sum_sub_distrib]
    refine le_trans (sum_le_sum ?_) h
    intro z _
    have two (i : Fin 2) : i = 0 ∨ i = 1 := by omega
    rcases two (p z) with a|a <;> rcases two (q z) with b|b <;>
      rw [a,b] <;> first | exact le_abs_self _ | (rw [abs_sub_comm]; exact le_abs_self _) | simp

theorem binary_budgets (w : Fin 2 → Bool) (v : Bool) (n : ℕ) (H B : ℝ) :
    (∃ J F, legal w v n J F ∧ headFits v n J H ∧ fieldFits F B) ↔
    ∃ T, Ant.legal w v n T ∧ Ant.headFits T v n H ∧ Ant.siteRange T n ≤ B := by
  constructor
  · rintro ⟨J,F,hf,hh,hb⟩
    obtain ⟨T,rfl,ht,_,h⟩ := replace hf
    exact ⟨T,ht,hh,(binary_field T n B).mp (h B hb)⟩
  · rintro ⟨T,ht,hh,hb⟩
    exact ⟨T.head,expand n T,expand_legal T ht,hh,(binary_field T n B).mpr hb⟩

variable {m : ℕ} (w : Fin m → Bool) (hr : ∃ i, w i = true) (hl : ∃ i, w i = false)
include hr hl

theorem root_lower (v : Bool) :
    ENNReal.ofReal (Real.sqrt (1 + 2/(Ant.fraction w true * Ant.fraction w false))) ≤
      liminf (fun n : ℕ => optimum w v n ^ ((n:ℝ)⁻¹)) atTop := by
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hr.choose.isLt)⟩
  simp only [same_optimum]
  exact auditedR4 w hr hl v

theorem finite (v : Bool) (n : ℕ) : optimum w v n < ⊤ := by
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hr.choose.isLt)⟩
  rw [same_optimum]
  exact auditedFinite w hr hl v n

theorem sharp :
    let L := Real.sqrt (1 + 2 / (Ant.fraction w true * Ant.fraction w false))
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (v : Bool) (n : ℕ), 6 ≤ n →
      a * (L ^ n / Real.sqrt n) ≤ (optimum w v n).toReal ∧
      (optimum w v n).toReal ≤ b * (L ^ n / Real.sqrt n) := by
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hr.choose.isLt)⟩
  simp only [same_optimum]
  exact auditedSharp w hr hl

omit hr hl in
theorem exact_even (word : Fin 2 → Bool) (hw : word 0 ≠ word 1) (v : Bool) (k : ℕ) :
    let n := 2*k+2
    let price : ℝ := Ant.exactPrice k
    optimum word v n = ENNReal.ofReal price ∧
    (∀ B : ℝ, (∃ J F, legal word v n J F ∧ fits v n J F B) ↔ price ≤ B) ∧
    ∀ H B : ℝ, (∃ J F, legal word v n J F ∧ headFits v n J H ∧ fieldFits F B) ↔
      (Ant.exactHead k : ℝ) ≤ H ∧ price - Ant.exactHead k ≤ B := by
  simp only [same_optimum, total_budgets, binary_budgets]
  exact auditedExact word hw v k

end Nonlinear

namespace Nonlinear
open Finset

/-- With two phases, equality of the field cost before and after compression
    forces the original field to be additive up to a constant. -/
theorem binary_rigid {n : ℕ} (J : Head) (F : Field 2 n)
    (hf : fieldFits F (Ant.siteRange (compress J F) n)) :
    ∃ c : ℝ, ∀ p, F p = c + expand n (compress J F) p := by
  obtain ⟨q,hq⟩ := compress_bounds J F
  let G : Field 2 n := fun p => -F p
  obtain ⟨r,hr⟩ := compress_bounds J G
  refine ⟨F q,fun p => le_antisymm ?_ (hq p).2⟩
  have bound : Ant.siteRange (compress J F) n ≤
      expand n (compress J F) p + expand n (compress J G) p := by
    unfold Ant.siteRange expand
    rw [← sum_attach, attach_eq_univ, ← sum_add_distrib]
    apply sum_le_sum
    rintro ⟨⟨x,y⟩, h⟩ _
    simp only [compress, dite_eq_left h]
    exact LocalDrops.binary_gap F ⟨(x,y),h⟩ _
  have upper := (hr p).2
  change -F r + expand n (compress J G) p ≤ -F p at upper
  linarith only [upper,hf r q,bound]

/-- Optimal total or optimal field budget on any positive even binary square
    forces additivity of the given field. No assumption of optimality of J. -/
theorem exact_rigid {word : Fin 2 → Bool} (hw : word 0 ≠ word 1)
    {k : ℕ} {v : Bool} {J : Head} {F : Field 2 (2*k+2)}
    (hf : legal word v (2*k+2) J F)
    (tight : fits v (2*k+2) J F (Ant.exactPrice k) ∨
      fieldFits F ((Ant.exactPrice k : ℝ) - Ant.exactHead k)) :
    ∃ c : ℝ, ∀ p, F p = c + expand (2*k+2) (compress J F) p := by
  let n := 2*k+2
  let P : ℝ := Ant.exactPrice k
  let H : ℝ := Ant.exactHead k
  let C := compress J F
  have ht := compress_legal hf
  have site : P - H ≤ Ant.siteRange C n := by
    have a := R4.Binary.fieldLower hw (R4.valid_iff.mp ((Ant.legal_iff C).mp ht))
    dsimp only [P,H]
    rw [← R4.Binary.formula hw v,← R4.Binary.headFormula hw v,R4.Binary.cost,add_sub_cancel_left]
    exact a
  apply binary_rigid
  intro p q
  have small : F p ≤ F q + (P - H) := by
    rcases tight with h|h
    · have hh : Ant.headFits C v n (P - F p + F q) := by
        intro x y hi d hd u t hu e he
        change J x y d ≤ J u t e + (P - F p + F q)
        change fits v n J F P at h
        linarith only [h x y hi d hd p u t hu e he q]
      have le : H ≤ P - F p + F q :=
        (((auditedExact word hw v k).2.2 _ _).mp ⟨C,ht,hh,le_refl (Ant.siteRange C n)⟩).1
      linarith only [le]
    · exact h p q
  exact small.trans (add_le_add_right site _)

end Nonlinear
