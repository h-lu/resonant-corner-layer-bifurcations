module
public import Resonant.ShapeOrder.Reduction

@[expose] public noncomputable section
namespace Corner.ShapeSlide
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}

structure Domain (I K : Set ℝ) : Prop where
  opened : IsOpen I
  compact : IsCompact K
  inside : K ⊆ I

lemma periodic_diff (ho : IsOpen I) (hu : Radial I U) (hr : ρ ∈ I) (t : ℝ) :
    Function.Periodic (fun x => DifferentiableAt ℝ (Function.uncurry U) ((ρ,x),t)) period := by
  intro x
  let a : Plane × ℝ := ((0,period),0)
  have he : (fun q => Function.uncurry U (q+a)) =ᶠ[𝓝 ((ρ,x),t)] Function.uncurry U := by
    filter_upwards [continuousAt_fst.fst.eventually (ho.mem_nhds hr)] with q hq
    rcases q with ⟨⟨r,y⟩,s⟩
    simp only [Function.uncurry,a,Prod.mk_add_mk,add_zero]
    exact congrFun (hu.periodic _ hq _) _
  apply propext
  have hh := differentiableAt_comp_add_right (𝕜 := ℝ) (x := ((ρ,x),t)) (f := Function.uncurry U) a
  simpa only [a,Prod.mk_add_mk,add_zero] using hh.symm.trans ⟨fun h => h.congr_of_eventuallyEq he.symm,fun h => h.congr_of_eventuallyEq he⟩

lemma uniform (D : Domain I K) (hu : Radial I U) :
    ∃ C > 0, ∀ᶠ r in 𝓝 (0:ℝ), ∀ ρ ∈ K, ∀ x,
      DifferentiableAt ℝ (Function.uncurry U) ((ρ,x),r) ∧ |U (ρ,x) r| ≤ C := by
  have hc := D.compact.prod (isCompact_Icc (a := 0) (b := period))
  have hs (q : Plane) (hq : q ∈ K ×ˢ Icc 0 period) :=
    hu.smooth q (show q ∈ Sector I from ⟨D.inside hq.1,trivial⟩)
  have hf : ContinuousOn (fun p => U p 0) (K ×ˢ Icc 0 period) := fun q hq =>
    ((hs q hq).continuousAt.comp (f := fun p => (p,0)) (x := q)
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hf
  let C := |A|+1
  let good (r : ℝ) (p : Plane) := DifferentiableAt ℝ (Function.uncurry U) (p,r) ∧ |U p r| ≤ C
  have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ p ∈ K ×ˢ Icc 0 period, good r p := by
    apply hc.eventually_forall_of_forall_eventually
    intro q hq
    have ha := (hs q hq).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    have hb : |U q 0| < C :=
      lt_of_le_of_lt (hA q hq) (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))
    have ht : Tendsto Prod.swap (𝓝 ((0:ℝ),q)) (𝓝 (q,0)) := continuous_swap.tendsto _
    filter_upwards [ht.eventually (ha.eventually (by simp)),ht.eventually
      (ha.continuousAt.abs.eventually (ge_mem_nhds hb))] with y h₁ h₂
    exact ⟨h₁.differentiableAt (by simp),h₂⟩
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [he] with r he ρ hr x
  have hp : Function.Periodic (fun y => good r (ρ,y)) period := by
    intro y
    have hh := periodic_diff D.opened hu (D.inside hr) r y
    dsimp only [good] at hh ⊢
    rw [hu.periodic ρ (D.inside hr),hh]
  obtain ⟨y,hy,hxy⟩ := hp.exists_mem_Ico₀ Meridian.positive x
  exact Eq.mpr hxy (he (ρ,y) ⟨hr,Ico_subset_Icc_self hy⟩)

end Corner.ShapeSlide
