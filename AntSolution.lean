module

public import Combined
public import Registers

@[expose] public section
noncomputable section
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
  exact ⟨Nonlinear.finite w hr hl, Nonlinear.sharp w hr hl⟩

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
  dsimp only
  generalize hk : n / 2 = k
  split
  · rw [show n+1 = 2*k+1 by omega]
    exact (Nonlinear.exact_odd w hw v k).2.2 H B
  · rw [show n+1 = 2*k+2 by omega, (Nonlinear.exact_even w hw v k).2.2 H B,
      (R4.Prices.evenClosed k).2, (R4.Prices.evenClosed k).1]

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
  exact ⟨fun z => Rigidity.low (Heterogeneous.arcs rule J z), Heterogeneous.replace h⟩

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
  exact ⟨⟨_,Rigidity.attained h⟩,fun _ hf => Rigidity.price hf,Rigidity.criterion h⟩

end AntClock
