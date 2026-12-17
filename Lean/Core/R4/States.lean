module

public import R4.Model

@[expose] public section
noncomputable section
namespace R4
open Finset
variable {m n : ℕ} {w : Word m} {vp : Bool} {C : Clock m}

abbrev Field (m : ℕ) := ℤ × ℤ → Fin m

def board (n : ℕ) : Finset (ℤ × ℤ) :=
  (Ico 0 (n:ℤ)) ×ˢ (Ico 0 (n:ℤ))

def score (C : Clock m) (n : ℕ) (x y : ℤ) (h : Bool) (P : Field m) :=
  C.J x y h + ∑ a ∈ board n, C.φ a.1 a.2 (P a)

def advance (P : Field m) (x y : ℤ) : Field m :=
  fun a => if a = (x,y) then finRotate m (P a) else P a

-- The class fixes the axis, so a sign h encodes the full heading.
def Valid (w : Word m) (vp : Bool) (n : ℕ) (C : Clock m) : Prop :=
  ∀ x y, Inside n x y → ∀ h : Bool, ∀ P : Field m,
    let v := vert vp x y
    let g := if w (P (x,y)) = v then h else !h
    let u := if v then x + step g else x
    let t := if v then y else y + step g
    Inside n u t →
      1 ≤ score C n u t g (advance P x y) - score C n x y h P

def RangeBound (n : ℕ) (C : Clock m) (R : ℝ) : Prop :=
  ∀ x y, Inside n x y → ∀ h P u t, Inside n u t → ∀ g Q,
    score C n x y h P - score C n u t g Q ≤ R

theorem update (C : Clock m) (P : Field m) (x y : ℤ) (hin : Inside n x y)
    (u t : ℤ) (h g : Bool) :
    score C n u t g (advance P x y) - score C n x y h P =
    C.φ x y (finRotate m (P (x,y))) - C.φ x y (P (x,y)) +
      (C.J u t g - C.J x y h) := by
  have mem : (x,y) ∈ board n := by simpa [board, Inside, and_assoc] using hin
  have he (a : ℤ × ℤ) :
      C.φ a.1 a.2 (advance P x y a) - C.φ a.1 a.2 (P a) =
      if a = (x,y) then C.φ x y (finRotate m (P (x,y))) - C.φ x y (P (x,y)) else 0 := by
    by_cases ha : a = (x,y)
    · subst a; simp [advance]
    · simp [advance, ha]
  unfold score
  rw [add_sub_add_comm, ← sum_sub_distrib]
  simp_rw [he]
  simp [mem,add_comm]

theorem valid_iff : Valid w vp n C ↔ Gains w vp n C := by
  constructor
  · intro hv x y hi h i
    have h₁ := hv x y hi h (fun _ => i)
    dsimp only at h₁ ⊢
    intro hdest
    have h₂ := h₁ hdest
    rw [update _ _ _ _ hi] at h₂
    exact h₂
  · intro hg x y hi h P
    dsimp only
    intro hdest
    rw [update _ _ _ _ hi]
    exact hg x y hi h (P (x,y)) hdest

theorem range_head (hw : Mixed w) {R : ℝ} (hr : RangeBound n C R) : HeadBound n C R := by
  intro x y hi h u t hu g
  let P : Field m := fun _ => ⟨0,hw.length⟩
  simpa [score] using hr x y hi h P u t hu g P
end R4
