module

public import R4.Model

@[expose] public section
noncomputable section
namespace R4
variable {m n : ℕ} {w : Word m} {vp : Bool} {C : Clock m}

def horiz (C : Clock m) (v sx : Bool) (x y : ℤ) :=
  if v then -C.J (x-step sx) y (!sx) else C.J x y sx

def vertical (C : Clock m) (v sy : Bool) (x y : ℤ) :=
  if v then C.J x y sy else -C.J x (y-step sy) (!sy)

def thru (v sx sy : Bool) : Bool := if sx = sy then v else !v

theorem localStep (hw : Mixed w) (hg : Gains w vp n C) (x y : ℤ) (v sx sy : Bool)
    (hv : vert vp x y = v) (hi : Inside n x y)
    (hx : ∀ s, Inside n (x+step s) y) (hy : ∀ s, Inside n x (y+step s)) :
    let X := horiz C v sx x y
    let Y := vertical C v sy x y
    let c := freq w (thru v sx sy)
    1 + (X+Y) ≤ c * (horiz C (!v) sx (x+step sx) y + X) ∧
    1 + (X+Y) ≤ c * (vertical C (!v) sy x (y+step sy) + Y) := by
  have h := hg x y hi
  rw [hv] at h
  dsimp only
  constructor
  · have hh := cycle hw (thru v sx sy) (C.φ x y)
        (horiz C (!v) sx (x+step sx) y - vertical C v sy x y)
        (horiz C v sx x y + vertical C v sy x y)
    rw [sub_add_add_cancel] at hh
    apply hh
    intro i
    specialize h (if v then sy else if w i = thru v sx sy then !sx else sx) i
    cases v <;> cases sx <;> cases sy <;> cases e : w i <;>
      simp [e, thru, horiz, vertical, hx, hy] at h ⊢ <;>
      simp [step, sub_eq_add_neg] at h ⊢ <;>
      linarith
  · have hh := cycle hw (thru v sx sy) (C.φ x y)
        (vertical C (!v) sy x (y+step sy) - horiz C v sx x y)
        (horiz C v sx x y + vertical C v sy x y)
    rw [← add_assoc (_ - _), sub_add_cancel] at hh
    apply hh
    intro i
    specialize h (if v then if w i = thru v sx sy then !sy else sy else sx) i
    cases v <;> cases sx <;> cases sy <;> cases e : w i <;>
      simp [e, thru, horiz, vertical, hx, hy] at h ⊢ <;>
      simp [step, sub_eq_add_neg] at h ⊢ <;>
      linarith
end R4
