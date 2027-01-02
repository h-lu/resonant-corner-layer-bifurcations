module
public import Resonant.JetPull.Physical
public import Resonant.Trial.Rate

@[expose] public noncomputable section
namespace Corner.JetPull
open Set Filter Topology Metric MeasureTheory TopologicalSpace Away Mixed Isolate
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 430000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x y : X} {f : X → Y} {R : Regime ι} {a w : ι → X} {F : ι → X → Y} {G : ι → Y → Z}
  {n k : ℕ} {b : Bool} {M r h : ℝ}
open Physical Folds Crossing Outside
variable {N : ℕ} {d e : Data N} {B : Base N} {v : Normal} {D S T : Set (E N)}
  {U V : Family N} {σ : ι → ℝ} {ξ : ι → E N}
variable {A : Line} {g : ℝ × ℝ → E N}


abbrev Angles := ℝ × ℝ
abbrev Slot := ℝ × Angles
abbrev Space := ℝ × Slot

def Repeat (q : Angles → Y) :=
  (∀ x, Function.Periodic (fun t => q (t,x)) period) ∧
  ∀ x, Function.Periodic (fun t => q (x,t)) period

variable {q : Angles → Y}

lemma Repeat.jets (hq : Repeat q) (i : ℕ) : Repeat (iteratedFDeriv ℝ i q) := by
  constructor
  · have he : (fun r => q (r + (period,0))) = q := by
      funext ⟨s,t⟩
      rw [Prod.mk_add_mk,add_zero]
      exact hq.1 t s
    intro y x
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := q) i (period,0) (x,y)
    rw [he,Prod.mk_add_mk,add_zero] at h
    exact h.symm
  · have he : (fun r => q (r + (0,period))) = q := by
      funext ⟨s,t⟩
      rw [Prod.mk_add_mk,add_zero]
      exact hq.2 s t
    intro x y
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := q) i (0,period) (x,y)
    rw [he,Prod.mk_add_mk,add_zero] at h
    exact h.symm

omit [NormedSpace ℝ Y] in
lemma Repeat.bound (hq : Repeat q) (hs : Continuous q) :
    ∃ C > 0, ∀ w, ‖q w‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) period ×ˢ Icc (0:ℝ) period)).exists_bound_of_continuousOn hs.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨s,hs,he⟩ := (hq.1 y).exists_mem_Ico₀ Meridian.positive x
  obtain ⟨t,ht,hf⟩ := (hq.2 s).exists_mem_Ico₀ Meridian.positive y
  rw [he,hf]
  exact (hC (s,t) ⟨Ico_subset_Icc_self hs,Ico_subset_Icc_self ht⟩).trans
    ((le_abs_self _).trans (by linarith))

lemma Repeat.path (hq : Repeat q) (hs : ContDiff ℝ ∞ q) (R : Regime ι) (p : ι → Space) (n : ℕ) :
    Path R p false n (fun _ u => q u.2.2) := by
  apply Run.pre ((ContinuousLinearMap.snd ℝ ℝ Angles).comp
    (ContinuousLinearMap.snd ℝ ℝ Slot)) (f := fun _ => q)
  apply Run.of_iterated (Eventually.of_forall fun _ => hs.contDiffAt)
  intro k _
  obtain ⟨C,hC,hb⟩ := (hq.jets k).bound (hs.continuous_iteratedFDeriv (by simp))
  exact Cost.of_le (Rate.const R hC.le) (Eventually.of_forall fun _ => hb _)

lemma repeat_fst (hp : Function.Periodic A period) : Repeat (fun q => A q.1) :=
  ⟨fun _ => hp,fun _ _ => rfl⟩

end Corner.JetPull
