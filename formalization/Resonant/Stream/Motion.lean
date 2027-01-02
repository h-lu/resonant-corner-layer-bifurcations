module
public import Resonant.Stream.Interval

@[expose] public noncomputable section
namespace Corner.Stream
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {g u : ℝ → X} {K L : ℝ≥0} {a b c r s t : ℝ}


structure Ready (F : X → X) : Prop where
  smooth : ContDiff ℝ ∞ F
  compact : HasCompactSupport F

def Path (F : X → X) (g : ℝ → X) := ∀ t, HasDerivAt g (F (g t)) t

lemma Ready.lipschitz (H : Ready F) : ∃ K : ℝ≥0, LipschitzWith K F :=
  H.smooth.lipschitzWith_of_hasCompactSupport H.compact (by simp)

lemma Ready.exists_path [CompleteSpace X] (H : Ready F) (x : X) :
    ∃ g, g 0 = x ∧ Path F g := by
  obtain ⟨K,hK⟩ := H.lipschitz
  obtain ⟨B,hB⟩ := H.compact.exists_bound_of_continuousOn H.smooth.continuous.continuousOn
  apply global (L := ⟨|B|,abs_nonneg _⟩) hK _ x
  intro y
  by_cases h : y ∈ tsupport F
  · exact (hB y h).trans (le_abs_self _)
  rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
  exact abs_nonneg B

lemma Path.diff (h : Path F g) : Differentiable ℝ g :=
  fun t => (h t).differentiableAt

lemma Path.smooth (h : Path F g) (H : Ready F) : ContDiff ℝ ∞ g := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr h.diff.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨h.diff,by simp,?_⟩
    rw [show deriv g = F ∘ g from funext fun t => (h t).deriv]
    exact (H.smooth.of_le (by simp)).comp ih

lemma Path.translate (hg : Path F g) (a : ℝ) : Path F (fun t => g (t+a)) := by
  intro t
  simpa [Function.comp_def] using (hg (t+a)).scomp t ((hasDerivAt_id' t).add_const a)

lemma Path.unique (hg : Path F g) (hu : Path F u) (H : Ready F) (he : g t = u t) : g = u := by
  obtain ⟨K,hK⟩ := H.lipschitz
  exact ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => univ)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨hg t,trivial⟩) (fun t => ⟨hu t,trivial⟩) he

lemma Path.periodic (hg : Path F g) (H : Ready F) (he : g s = g t) :
    Function.Periodic g (s-t) := by
  have ht := (hg.translate (s-t)).unique hg H (t := t) (by simpa using he)
  exact fun x => congrFun ht x

lemma Path.meet (hg : Path F g) (hu : Path F u) (H : Ready F) (he : g s = u t) :
    Set.range g = Set.range u := by
  have ht := (hg.translate (s-t)).unique hu H (t := t) (by simpa using he)
  rw [← ht]
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a-(s-t),by simp⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,rfl⟩


end Corner.Stream
