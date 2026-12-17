module

public import Upper
public import Formula

@[expose] public section
noncomputable section
namespace R4.Odd
open Finset Ant
variable {w : Word 2} {v : Bool} {k : ℕ} {C : Clock 2} {H : ℝ}

theorem lower (hw : w 0 ≠ w 1) (h : Valid w v (2*k+1) C) (hr : HeadBound (2*k+1) C H) :
    oddHead k ≤ H ∧ oddField k ≤ Binary.fieldCost (2*k+1) C := by
  cases k with
  | zero =>
    have hh := hr 0 0 (by norm_num [Inside]) true 0 0 (by norm_num [Inside]) true
    have hf : 0 ≤ Binary.fieldCost (2*0+1) C := sum_nonneg fun i _ => abs_nonneg _
    norm_num [oddHead,oddField,oddSum,sum_range_succ] at hh hf ⊢
    exact ⟨hh,hf⟩
  | succ k =>
    rw [show 2*(k+1)+1=2*k+3 by omega] at h hr ⊢
    rw [← headFormula,← fieldFormula]
    exact ⟨corner hw (valid_iff.mp h) hr,fieldLower hw (valid_iff.mp h)⟩

theorem witness (hw : w 0 ≠ w 1) (v : Bool) (k : ℕ) :
    ∃ C : Clock 2, Valid w v (2*k+1) C ∧ HeadBound (2*k+1) C (oddHead k) ∧
      Binary.fieldCost (2*k+1) C = oddField k := by
  cases k with
  | zero =>
    refine ⟨⟨fun _ _ _ => 0,fun _ _ _ => 0⟩,?_,?_,?_⟩
    · rw [valid_iff]
      intro x y hi h i
      dsimp only
      intro ht
      unfold Inside at hi ht
      unfold step at ht
      split_ifs at ht <;> omega
    · intro x y hi b u t hu g
      norm_num [oddHead,oddSum]
    · norm_num [Binary.fieldCost,Binary.gap,oddField,oddSum,sum_range_succ]
  | succ k =>
    rw [show 2*(k+1)+1=2*k+3 by omega,← headFormula,← fieldFormula]
    exact upper hw v k

theorem head_equiv (T : Ant.Tables 2) (v : Bool) (n : ℕ) (H : ℝ) :
    Ant.headFits T v n H ↔ HeadBound n (Ant.project v T) H := by
  constructor
  · intro h x y hi b u t hu g
    exact sub_le_iff_le_add'.mpr (h x y (Ant.member.mpr hi) _ (Ant.toAxis _ b)
      u t (Ant.member.mpr hu) _ (Ant.toAxis _ g))
  · intro h x y hi d hd u t hu e he
    rw [← Ant.back hd,← Ant.back he]
    exact sub_le_iff_le_add'.mp (h x y (Ant.member.mp hi) (Ant.sign d)
      u t (Ant.member.mp hu) (Ant.sign e))

theorem exactOdd : Ant.ExactOddClaim := by
  intro w hw v k
  dsimp only
  obtain ⟨C,hc,hr,hf⟩ := witness hw v k
  have threshold (B : ℝ) :
      (∃ T, legal w v (2*k+1) T ∧ fits T v (2*k+1) B) ↔ oddHead k + oddField k ≤ B := by
    constructor
    · rintro ⟨T,ht,ha⟩
      obtain ⟨a,b⟩ := lower hw ((legal_iff T).mp ht) (Binary.splitRange.mp ((fits_iff T).mp ha))
      linarith only [a,b]
    · intro h
      refine ⟨liftClock C,?_,?_⟩
      · rw [legal_iff,project_lift]; exact hc
      · rw [fits_iff,project_lift,Binary.splitRange,hf]
        intro x y hi b u t hu g
        exact (hr x y hi b u t hu g).trans (le_sub_iff_add_le.mpr h)
  refine ⟨le_antisymm ?_ ?_,threshold,?_⟩
  · exact iInf_le_of_le _ (iInf_le_of_le ((threshold _).mpr le_rfl) le_rfl)
  · exact le_iInf fun B => le_iInf fun h => ENNReal.ofReal_le_ofReal ((threshold B).mp h)
  · intro H F
    have sf (T : Tables 2) : siteRange T (2*k+1) =
        Binary.fieldCost (2*k+1) (project v T) := rfl
    constructor
    · rintro ⟨T,ht,ha,hb⟩
      obtain ⟨a,b⟩ := lower hw ((legal_iff T).mp ht) ((head_equiv T _ _ _).mp ha)
      exact ⟨a,b.trans hb⟩
    · rintro ⟨a,b⟩
      refine ⟨liftClock C,?_,?_,?_⟩
      · rw [legal_iff,project_lift]; exact hc
      · rw [head_equiv,project_lift]
        intro x y hi u z t hu g
        exact (hr x y hi u z t hu g).trans a
      · rw [sf,project_lift,hf]; exact b

#print axioms exactOdd
end R4.Odd
