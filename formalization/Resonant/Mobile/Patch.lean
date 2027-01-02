module
public import Resonant.Mobile.Tracks

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}

/-- Both representatives, retaining the same choice of inverse throughout. -/
structure Patch (d e : Data N) (Φ Ψ : E N → E N) : Prop where
  forward : ∀ x ∈ d.closed, ContDiffAt ℝ ∞ Φ x ∧ Φ x ∈ e.closed ∧ Ψ (Φ x) = x
  backward : ∀ y ∈ e.closed, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ d.closed ∧ Φ (Ψ y) = y
  maps : MapsTo Φ d.Ω e.Ω
  invMaps : MapsTo Ψ e.Ω d.Ω

lemma patch (h : DomainChart d e Φ) : ∃ Ψ, Patch d e Φ Ψ := by
  obtain ⟨Ψ,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨Ψ,h₁,h₂,h₃,h₄⟩

lemma Patch.symm (h : Patch d e Φ Ψ) : Patch e d Ψ Φ :=
  ⟨h.backward,h.forward,h.invMaps,h.maps⟩

lemma on_closure {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : E N → Y} (he : Geometry e) (hy : y ∈ e.closed) (hf : ContDiffAt ℝ ∞ f y)
    (hg : ContDiffAt ℝ ∞ g y) (h : f =ᶠ[𝓝[e.Ω] y] g) (j : ℕ) :
    iteratedFDeriv ℝ j f y = iteratedFDeriv ℝ j g y := by
  have : NeBot (𝓝[e.Ω] y) := mem_closure_iff_nhdsWithin_neBot.mp hy
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hf.continuousAt_iteratedFDeriv (k := j) (by simp)).continuousWithinAt (s := e.Ω))
    (hg.continuousAt_iteratedFDeriv (k := j) (by simp)).continuousWithinAt
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_nhdsWithin_iff.mp h).eventually_nhds] with z hz h'
  have hh : f =ᶠ[𝓝 z] g :=
    (h'.and (he.isOpen.eventually_mem hz)).mono fun _ hw => hw.1 hw.2
  exact (hh.iteratedFDeriv ℝ j).eq_of_nhds

lemma Patch.inverse_jet (h : Patch d e Φ Ψ) (he : Geometry e)
    (hy : y ∈ e.closed) (hi : (fderiv ℝ Φ (Ψ y)).IsInvertible) (j : ℕ) :
    iteratedFDeriv ℝ j (fderiv ℝ Ψ) y =
      iteratedFDeriv ℝ j (ContinuousLinearMap.inverse ∘ (fderiv ℝ Φ ∘ Ψ)) y := by
  obtain ⟨hr,hm,_⟩ := h.backward _ hy
  have hs := ((h.forward _ hm).1.fderiv_right (m := ∞) (by simp)).comp y hr
  apply on_closure he hy (hr.fderiv_right (by simp)) (hi.contDiffAt_map_inverse.comp y hs)
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hs.continuousAt.eventually hi.eventually_nhds)] with z hz hi'
  have hz' := h.backward _ (subset_closure hz)
  have eh : Φ ∘ Ψ =ᶠ[𝓝 z] id :=
    (he.isOpen.eventually_mem hz).mono fun _ hw => (h.backward _ (subset_closure hw)).2.2
  have hd := fderiv_comp z ((h.forward _ hz'.2.1).1.differentiableAt (by simp))
    (hz'.1.differentiableAt (by simp))
  rw [eh.fderiv_eq,fderiv_id] at hd
  apply ContinuousLinearMap.ext
  intro w
  apply Eq.symm
  apply hi'.inverse_apply_eq.mpr
  exact congrArg (fun L : E N →L[ℝ] E N => L w) hd

lemma Patch.pull_jet {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E N → Y} (h : Patch d e Φ Ψ) (he : Geometry e)
    (hy : y ∈ e.closed) (hf : ContDiffAt ℝ ∞ f y) (j : ℕ) :
    iteratedFDeriv ℝ j f y = iteratedFDeriv ℝ j ((f ∘ Φ) ∘ Ψ) y := by
  obtain ⟨hr,hm,hz⟩ := h.backward _ hy
  have hf' : ContDiffAt ℝ ∞ f (Φ (Ψ y)) := hz.symm ▸ hf
  exact on_closure he hy hf ((hf'.comp _ (h.forward _ hm).1).comp _ hr)
    (eventually_mem_nhdsWithin.mono fun z hz' =>
      congrArg f (h.backward _ (subset_closure hz')).2.2.symm) j


end Corner.Mobile
