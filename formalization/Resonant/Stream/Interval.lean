module
public import Corner.Basic

@[expose] public noncomputable section
namespace Corner.Stream
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {F : X → X} {g u : ℝ → X} {K L : ℝ≥0} {a b c r s t : ℝ}


def Solves (F : X → X) (g : ℝ → X) (a : ℝ) :=
  ∀ t ∈ Ioo (-a) a, HasDerivAt g (F (g t)) t

theorem interval (hl : LipschitzWith K F) (hb : ∀ x, ‖F x‖ ≤ L) (x : X)
    (ha : 0 < a) : ∃ g, g 0 = x ∧ Solves F g a := by
  let z : Icc (-a) a := ⟨0,(neg_nonpos.mpr ha.le),ha.le⟩
  let C : ℝ≥0 := ⟨L*a,by positivity⟩
  have hi : IsPicardLindelof (fun _ => F) z x C 0 L K := by
    refine ⟨fun _ _ => hl.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ y _ => hb y,?_⟩
    simp [z,C]
    exact le_rfl
  obtain ⟨g,hg,hs⟩ := hi.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨g,hg,fun t ht => (hs t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

omit [CompleteSpace X] in
lemma agree (hl : LipschitzWith K F) (hg : Solves F g a) (hu : Solves F u b)
    (he : g 0 = u 0) (ht : |t| < a) (ht' : |t| < b) : g t = u t := by
  have ha := lt_min ht ht'
  have hpos := (abs_nonneg _).trans_lt ha
  have h₁ : Ioo (-(min a b)) (min a b) ⊆ Ioo (-a) a :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left ..)) (min_le_left ..)
  have h₂ : Ioo (-(min a b)) (min a b) ⊆ Ioo (-b) b :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right ..)) (min_le_right ..)
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
    (fun _ _ => hl.lipschitzOnWith) ⟨neg_lt_zero.mpr hpos,hpos⟩
    (fun t ht => ⟨hg t (h₁ ht),trivial⟩) (fun t ht => ⟨hu t (h₂ ht),trivial⟩) he (abs_lt.mp ha)

theorem global (hl : LipschitzWith K F) (hb : ∀ x, ‖F x‖ ≤ L) (x : X) :
    ∃ g : ℝ → X, g 0 = x ∧ ∀ t : ℝ, HasDerivAt g (F (g t)) t := by
  choose G hG hs using fun t : ℝ => interval hl hb x (show 0 < |t|+1 by positivity)
  refine ⟨fun t => G t t,hG 0,fun t => ?_⟩
  have hi : |t| < |t|+1 := by linarith
  apply (hs t t (abs_lt.mp hi)).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds hi)] with s h
  exact agree hl (hs s) (hs t) ((hG s).trans (hG t).symm) (by linarith) h


end Corner.Stream
