module
public import Resonant.Control.Rate

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}

open Directional

def along (F : ℕ → Controls → ℝ → X) (z : ℕ × ControlLine) (a : ℝ) :=
  F z.1 (alongControl z.2 a)

lemma center {p : ℝ} (hh : Down H) {F : ℕ → Controls → ℝ → X}
    (ht : Tame (indexed hh ControlLine) p n (along F)) :
    Poly H (fun i r => iteratedDeriv n (F i r) 0) := by
  obtain ⟨C,hC,hb⟩ := (ht.each n le_rfl).out
  refine ⟨-C,C,hC,?_⟩
  filter_upwards [indexed_iff.mp hb] with i hi r hr
  have hv (u) (hu : Box u) :
      ∃ v, HasDerivAt (fun t => iteratedDeriv n (F i (move r u t)) 0) v 0 ∧
        ‖iteratedDeriv n (F i (move r u 0)) 0‖ ≤ C*(H i)^(-C) ∧ ‖v‖ ≤ C*(H i)^(-C) := by
    let j : ControlLine := (⟨r,hr⟩,⟨u,hu⟩)
    obtain ⟨v,hv,hz⟩ := hi j
    have hp := hh.1 i
    have h₀ : (0:ℝ) ∈ times (indexed hh ControlLine) p (i,j) :=
      abs_le.mp (by rw [abs_zero]; exact Real.rpow_nonneg hp.le p)
    exact ⟨v 0,hv.1 _ h₀,hz 0 h₀⟩
  constructor
  · simpa only [FiniteMean.move_zero] using (hv r hr).choose_spec.2.1
  intro u hu
  obtain ⟨v,he,_,hb⟩ := hv u hu
  exact ⟨v,he,hb⟩

lemma at_zero {p : ℝ} (hh : Down H) {F : ℕ → Controls → ℝ → X}
    (ht : Tame (indexed hh ControlLine) p 0 (along F)) :
    Poly H (fun i r => F i r 0) := by
  simpa only [iteratedDeriv_zero] using center hh ht


end Corner.Control
