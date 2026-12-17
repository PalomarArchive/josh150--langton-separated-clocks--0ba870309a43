module

public import R4.Sharp
public import R4.Faces

@[expose] public section
theorem auditedR4 : Ant.Claim := by
  intro m w hr hl v
  have mixed : ∀ l, ∃ i, w i = l := by intro l; cases l <;> assumption
  simp only [Ant.freq_eq,Ant.same_optimum]
  exact R4.r4 mixed v

#print axioms auditedR4

theorem auditedFinite : Ant.FiniteClaim := by
  intro m w hr hl v n
  apply R4.reference_finite _ v n
  intro l
  cases l <;> assumption

#print axioms auditedFinite

theorem auditedSharp : Ant.SharpClaim := by
  intro m w hr hl
  have mixed : ∀ l, ∃ i, w i = l := by intro l; cases l <;> assumption
  simp only [Ant.freq_eq,Ant.same_optimum]
  exact R4.sharp mixed

#print axioms auditedSharp

open R4 R4.Binary in
theorem auditedExact : Ant.ExactClaim := by
  intro w hw v k
  dsimp only
  have threshold (B : ℝ) :
      (∃ T, Ant.legal w v (2*k+2) T ∧ Ant.fits T v (2*k+2) B) ↔
        (Ant.exactPrice k : ℝ) ≤ B := by
    rw [← formula hw v]
    constructor
    · rintro ⟨T,hg,hr⟩
      exact necessary hw ((Ant.legal_iff T).mp hg) ((Ant.fits_iff T).mp hr)
    · intro h
      refine ⟨Ant.liftClock (Sharp.clock w v k),?_,?_⟩
      · rw [Ant.legal_iff,Ant.project_lift]
        exact Sharp.good (mixed hw) _ _ _
      · rw [Ant.fits_iff,Ant.project_lift]
        intro x y hi b P u t hu g Q
        exact (sufficient hw v k x y hi b P u t hu g Q).trans h
  refine ⟨le_antisymm ?_ ?_,threshold,?_⟩
  · exact iInf_le_of_le _ (iInf_le_of_le ((threshold _).mpr le_rfl) le_rfl)
  · exact le_iInf fun B => le_iInf fun h => ENNReal.ofReal_le_ofReal ((threshold B).mp h)

  · intro H F
    have hb (T : Ant.Tables 2) : Ant.headFits T v (2*k+2) H ↔
        HeadBound (2*k+2) (Ant.project v T) H := by
      constructor
      · intro h x y hi b u t hu g
        exact sub_le_iff_le_add'.mpr (h x y (Ant.member.mpr hi) _ (Ant.toAxis _ b)
          u t (Ant.member.mpr hu) _ (Ant.toAxis _ g))
      · intro h x y hi d hd u t hu e he
        rw [← Ant.back hd,← Ant.back he]
        exact sub_le_iff_le_add'.mp (h x y (Ant.member.mp hi) (Ant.sign d)
          u t (Ant.member.mp hu) (Ant.sign e))
    have sf (T : Ant.Tables 2) : Ant.siteRange T (2*k+2) =
        fieldCost (2*k+2) (Ant.project v T) := rfl
    rw [← formula hw v,← headFormula hw v,cost,add_sub_cancel_left]
    constructor
    · rintro ⟨T,hg,hh,hf⟩
      have ok := valid_iff.mp ((Ant.legal_iff T).mp hg)
      rw [sf] at hf
      exact ⟨corner hw ok ((hb T).mp hh),(fieldLower hw ok).trans hf⟩
    · rintro ⟨hh,hf⟩
      refine ⟨Ant.liftClock (Sharp.clock w v k),?_,?_,?_⟩
      · rw [Ant.legal_iff,Ant.project_lift]
        exact Sharp.good (mixed hw) _ _ _
      · rw [hb,Ant.project_lift]
        intro x y hi b u t hu g
        exact (head hw v k x y hi b u t hu g).trans hh
      · rw [sf,Ant.project_lift,fieldUpper hw]
        exact hf

#print axioms auditedExact
