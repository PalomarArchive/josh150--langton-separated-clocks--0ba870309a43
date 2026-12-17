module

public import R4.Price

@[expose] public section
noncomputable section
namespace R4.Binary
open Finset Sharp
variable {w : Word 2} {v : Bool} {C : Clock 2} {n k : ℕ}

theorem half (hw : w 0 ≠ w 1) (l : Bool) : freq w l = 1/2 := by
  unfold freq
  rw [Fin.sum_univ_two]
  cases l <;> cases e : w 0 <;> cases f : w 1 <;> simp [e,f] at hw ⊢

theorem mixed (hw : w 0 ≠ w 1) : Mixed w := by
  refine ⟨by decide, fun l => ?_⟩
  rw [half hw]; norm_num

theorem rot0 : finRotate 2 0 = 1 := by rw [← Ant.phase]; rfl
theorem rot1 : finRotate 2 1 = 0 := by rw [← Ant.phase]; rfl

-- The two increments are opposites. Keep the two interior rays even at a corner.
set_option maxHeartbeats 1200000 in
theorem localPair (hw : w 0 ≠ w 1) (hg : Gains w v n C) (x y : ℤ) (a s t : Bool)
    (hv : vert v x y = a) (hi : Inside n x y)
    (hx : Inside n (x-step s) y) (hy : Inside n x (y-step t)) :
    let X := horiz C a s x y
    let Y := vertical C a t x y
    let h := if a then t else s
    1+X+Y ≤ |C.φ x y 0 - C.φ x y 1| ∧
    2+2*(X+Y) ≤ C.J x y h - C.J x y (!h) ∧
    (Inside n (x+step s) y → 2+X+2*Y ≤ horiz C (!a) s (x+step s) y) ∧
    (Inside n x (y+step t) → 2+2*X+Y ≤ vertical C (!a) t x (y+step t)) := by
  let l := thru a s t
  let r := if w 0 = l then C.φ x y 0 - C.φ x y 1 else C.φ x y 1 - C.φ x y 0
  have hr : r ≤ |C.φ x y 0 - C.φ x y 1| := by
    unfold r; split
    · exact le_abs_self _
    · rw [abs_sub_comm]; exact le_abs_self _
  have gain (h b : Bool) :
      let g := if b = a then h else !h
      let u := if a then x + step g else x
      let z := if a then y else y + step g
      Inside n u z → 1 ≤ (if b = l then -r else r) + (C.J u z g - C.J x y h) := by
    have p := hg x y hi h 0
    have q := hg x y hi h 1
    rw [hv,rot0] at p
    rw [hv,rot1] at q
    by_cases e : w 0 = b
    · rw [e] at p
      by_cases eb : b = l <;> simpa [r,e,eb] using p
    · have f : w 1 = b := by cases b <;> cases h₀ : w 0 <;> cases h₁ : w 1 <;> simp_all
      rw [f] at q
      have eq : (w 0 = l) = (b ≠ l) := by
        cases b <;> cases h₀ : w 0 <;> cases hl : l <;> simp_all
      by_cases eb : b = l <;> simpa [r,eq,eb] using q
  have p := gain (if a then t else s) (!l)
  have q := gain (!(if a then t else s)) l
  have u := gain (if a then t else s) l
  simp only [sub_eq_add_neg] at hr
  dsimp only
  cases a <;> cases s <;> cases t <;>
    simp [l,thru,horiz,vertical,step,sub_eq_add_neg] at p q u hx hy ⊢ <;>
    simp only [hx,hy,forall_const] at p q <;>
    refine ⟨?_,?_,?_,?_⟩ <;>
    first | linarith only [p,q,hr] | (intro ht; first | linarith only [p,q] | linarith only [p,u ht])
end R4.Binary
