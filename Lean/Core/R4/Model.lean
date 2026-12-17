module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
noncomputable section
namespace R4
open Finset
variable {m : ℕ}

abbrev Word (m : ℕ) := Fin m → Bool

def freq (w : Word m) (l : Bool) : ℝ :=
  (∑ i, if w i = l then (1 : ℝ) else 0) / m

structure Mixed (w : Word m) : Prop where
  length : 0 < m
  pos : ∀ l, 0 < freq w l

variable {w : Word m}
theorem Mixed.add (hw : Mixed w) (l : Bool) : freq w l + freq w (!l) = 1 := by
  have hm : (0:ℝ) < m := by exact_mod_cast hw.length
  unfold freq
  rw [← add_div, ← sum_add_distrib]
  have he (i : Fin m) : (if w i = l then (1:ℝ) else 0) +
      (if w i = (!l) then (1:ℝ) else 0) = 1 := by cases l <;> cases w i <;> simp
  simp_rw [he]
  simp [hm.ne']

def Inside (n : ℕ) (x y : ℤ) : Prop := 0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < n
-- vp=true means vertical on even sites. Heading sign true means N or E.
def vert (vp : Bool) (x y : ℤ) : Bool :=
  if (x+y)%2 = 0 then vp else !vp
def step (s : Bool) : ℤ := if s then 1 else -1

structure Clock (m : ℕ) where
  J : ℤ → ℤ → Bool → ℝ
  φ : ℤ → ℤ → Fin m → ℝ

-- Only the score at the visited site changes. true = R, false = L.
def Gains (w : Word m) (vp : Bool) (n : ℕ) (C : Clock m) : Prop :=
  ∀ x y, Inside n x y → ∀ h : Bool, ∀ i : Fin m,
    let v := vert vp x y
    let g := if w i = v then h else !h
    let u := if v then x + step g else x
    let t := if v then y else y + step g
    Inside n u t →
      1 ≤ C.φ x y (finRotate m i) - C.φ x y i + (C.J u t g - C.J x y h)

def HeadBound (n : ℕ) (C : Clock m) (R : ℝ) : Prop :=
  ∀ x y, Inside n x y → ∀ h u t, Inside n u t → ∀ g, C.J x y h - C.J u t g ≤ R

-- One may choose different legal starting headings on different phases.
theorem cycle (hw : Mixed w) (l : Bool) (φ : Fin m → ℝ) (a z : ℝ)
    (h : ∀ i, 1 ≤ φ (finRotate m i) - φ i + (if w i = l then a else -z)) :
    1 + z ≤ freq w l * (a + z) := by
  have hm : (0:ℝ) < m := by exact_mod_cast hw.length
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  have he (i : Fin m) : (if w i = l then a else -z) =
      (if w i = l then (1:ℝ) else 0) * (a+z) - z := by split <;> ring
  simp_rw [he] at hs
  rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp, sub_self, zero_add,
    sum_sub_distrib, ← sum_mul] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  unfold freq
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

end R4
