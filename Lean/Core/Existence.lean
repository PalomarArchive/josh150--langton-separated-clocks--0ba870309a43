module

public import Bridge

@[expose] public section
/- A deliberately simple feasible clock. It puts the entire reset on one
   through phase at each site. No optimality is claimed for this witness. -/
noncomputable section
namespace R4
open Finset
variable {m n : ℕ} {w : Word m}

def slot (a i : Fin m) : ℕ := i.val + if i.val ≤ a.val then m else 0

theorem reset (a i : Fin m) :
    (slot a (finRotate m i) : ℝ) - slot a i = 1 - (if i = a then (m:ℝ) else 0) := by
  rw [← Ant.phase, sub_eq_sub_iff_add_eq_add]
  by_cases h : i = a
  · rw [ite_eq_left h]
    exact_mod_cast (show slot a (Ant.successor i) + m = 1 + slot a i by
      unfold slot Ant.successor; split_ifs <;> simp_all <;> omega)
  · rw [ite_eq_right h]
    exact_mod_cast (show slot a (Ant.successor i) + 0 = 1 + slot a i by
      unfold slot Ant.successor; split_ifs <;> simp_all <;> omega)

def base (m : ℕ) : ℝ := 3*m+1
def level (x y : ℤ) := (x+y).toNat
def witness (v : Bool) (a : Bool → Fin m) : Clock m where
  J x y h := if h then base m ^ level x y else -(base m ^ (level x y + 1))
  φ x y i := 3 * base m ^ level x y * slot (a (vert v x y)) i

theorem throughGain (v : Bool) (a : Bool → Fin m) (x y u t : ℤ) (h : Bool)
    (stepOk : u+t = x+y+step h) (hi : 0 ≤ x+y) (hu : 0 ≤ u+t) :
    (witness v a).J u t h - (witness v a).J x y h =
      3 * m * base m ^ level x y := by
  cases h
  · have he : level u t + 1 = level x y := by simp [step] at stepOk; unfold level; omega
    simp only [witness, Bool.false_eq_true, ite_false]; rw [he,pow_succ]; unfold base; ring
  · have he : level u t = level x y + 1 := by simp [step] at stepOk; unfold level; omega
    simp only [witness, ite_true, he, pow_succ,base]; ring

theorem reversalGain (v : Bool) (a : Bool → Fin m) (x y u t : ℤ) (h : Bool)
    (stepOk : u+t = x+y+step (!h)) (_hi : 0 ≤ x+y) (hu : 0 ≤ u+t) :
    -(2 * base m ^ level x y) ≤
      (witness v a).J u t (!h) - (witness v a).J x y h := by
  cases h
  · simp only [witness, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, base]; apply le_trans (b := 0)
    · exact neg_nonpos.mpr (by positivity)
    · rw [sub_neg_eq_add]; positivity
  · have he : level u t + 1 = level x y := by simp [step] at stepOk; unfold level; omega
    simp [witness,he]; linarith

theorem works (v : Bool) (a : Bool → Fin m) (ha : ∀ s, w (a s) = s) (n : ℕ) :
    Valid w v n (witness v a) := by
  rw [valid_iff]
  intro x y hi h i
  dsimp only
  let g := if w i = vert v x y then h else !h
  let u := if vert v x y then x + step g else x
  let t := if vert v x y then y else y + step g
  intro hu
  change Inside n u t at hu
  change 1 ≤ 3 * base m ^ level x y * (slot (a (vert v x y)) (finRotate m i) : ℝ) -
    3 * base m ^ level x y * (slot (a (vert v x y)) i : ℝ) +
    ((witness v a).J u t g - (witness v a).J x y h)
  rw [← mul_sub,reset]
  have hd : u+t = x+y+step g := by unfold u t; split <;> ring
  have hx : 0 ≤ x+y := add_nonneg hi.1 hi.2.2.1
  have ht : 0 ≤ u+t := add_nonneg hu.1 hu.2.2.1
  have hz : 1 ≤ base m ^ level x y := one_le_pow₀ (by unfold base; simp)
  by_cases e : w i = vert v x y
  · have eg : g = h := ite_eq_left e
    rw [eg] at hd ⊢
    rw [throughGain v a x y u t h hd hx ht]
    split <;> nlinarith [(show 0 ≤ (m:ℝ) * base m ^ level x y by unfold base; positivity)]
  · have eg : g = !h := ite_eq_right e
    have ne : i ≠ a (vert v x y) := fun he => e (he ▸ ha _)
    rw [eg] at hd ⊢
    rw [ite_eq_right ne]
    linarith [reversalGain v a x y u t h hd hx ht]

-- A finite bound even for arbitrary real tables, without enumerating fields.
theorem bounded (C : Clock m) (n : ℕ) : ∃ R : ℝ, RangeBound n C R := by
  let H := fun z : ℤ × ℤ => ∑ h : Bool, |C.J z.1 z.2 h|
  let F := fun z : ℤ × ℤ => ∑ i : Fin m, |C.φ z.1 z.2 i|
  let A := (∑ z ∈ board n, H z) + ∑ z ∈ board n, F z
  have lim (x y : ℤ) (hi : Inside n x y) (h : Bool) (P : Field m) :
      |score C n x y h P| ≤ A := by
    have hm : (x,y) ∈ board n := Ant.member.mpr hi
    have hh : |C.J x y h| ≤ H (x,y) :=
      single_le_sum (f := fun b => |C.J x y b|) (fun _ _ => abs_nonneg _) (mem_univ h)
    apply le_trans (abs_add_le _ _)
    refine add_le_add (hh.trans (single_le_sum (f := H) ?_ hm)) ?_
    · exact fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    · apply le_trans (abs_sum_le_sum_abs _ _)
      exact sum_le_sum fun z _ => single_le_sum (f := fun i => |C.φ z.1 z.2 i|)
        (fun _ _ => abs_nonneg _) (mem_univ (P z))
  refine ⟨A+A, ?_⟩
  intro x y hi h P u t hu g Q
  exact le_trans (le_abs_self _) ((abs_sub _ _).trans
    (add_le_add (lim x y hi h P) (lim u t hu g Q)))

theorem feasible (letters : ∀ l, ∃ i, w i = l) (v : Bool) (n : ℕ) :
    ∃ C : Clock m, Valid w v n C ∧ ∃ R, RangeBound n C R := by
  choose a ha using letters
  exact ⟨witness v a,works v a ha n,bounded _ _⟩

theorem M_finite (letters : ∀ l, ∃ i, w i = l) (v : Bool) (n : ℕ) : M w v n < ⊤ := by
  obtain ⟨C,hc,R,hr⟩ := feasible letters v n
  exact lt_of_le_of_lt (iInf_le_of_le C (iInf_le_of_le hc
    (iInf_le_of_le R (iInf_le_of_le hr le_rfl)))) ENNReal.ofReal_lt_top

theorem reference_finite (letters : ∀ l, ∃ i, w i = l) (v : Bool) (n : ℕ) :
    Ant.optimum w v n < ⊤ := by
  rw [Ant.same_optimum]
  exact M_finite letters v n

#print axioms M_finite
end R4
