module
public import Resonant.Holo.Probes
@[expose] public noncomputable section
namespace Corner.Holo
open Set Filter Topology Metric
open scoped Classical ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k N l : ℕ} {D : Set X} {S : Set (ComplexAmp k)} {g : X × ComplexAmp k → ℂ}
    {x : X} {y : ComplexAmp k} {t r : ℝ} {T : Set ℝ}

lemma spatial [CompactSpace ↥D] (hu : UniqueDiffOn ℝ D) (ho : IsOpen S)
    (hs : ∀ x ∈ D, ∀ y ∈ S, ContDiffAt ℝ ∞ g (x,y))
    (ha : ∀ x ∈ D, ∀ y ∈ S, DifferentiableAt ℂ (fun a => g (x,a)) y)
    (l : ℕ) :
    ∃ J : ComplexAmp k → (↥D →ᵇ (X [×l]→L[ℝ] ℂ)), ∀ y ∈ S,
      AnalyticAt ℂ J y ∧ ∀ x : ↥D, J y x = jets l g (x.val,y) := by
  obtain ⟨F,hc,he⟩ := bundle (S := S) (fun y (x : ↥D) => jets l g (x.val,y))
    (fun y h x => (jets_smooth (hs x x.2 y h) l).continuousAt.comp
      (x := (y,x)) (f := fun q : ComplexAmp k × ↥D => (q.2.val,q.1)) (by fun_prop))
  let A := (ContinuousMap.linearIsometryBoundedOfCompact ↥D (X [×l]→L[ℝ] ℂ) ℂ).toContinuousLinearEquiv
  refine ⟨A ∘ F, fun y hy => ⟨?_,he y hy⟩⟩
  exact (A.toContinuousLinearMap.analyticAt (F := ↥D →ᵇ (X [×l]→L[ℝ] ℂ)) _).comp
    (analytic_probes (separates_probe D l) ho hy hc (spatial_lines hu ho hs ha he))

lemma temporal {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : ℝ × ComplexAmp k → V} (ht : IsOpen T) (ht' : t ∈ T) (ho : IsOpen S)
    (hs : ∀ u ∈ T, ∀ y ∈ S, ContDiffAt ℝ ∞ F (u,y))
    (ha : ∀ u ∈ T, ∀ y ∈ S, DifferentiableAt ℂ (fun a => F (u,a)) y)
    (j : ℕ) (hy : y ∈ S) :
    AnalyticAt ℂ (fun a => iteratedDeriv j (fun u => F (u,a)) t) y := by
  let L := fun _ : Unit => ContinuousLinearMap.id ℂ V
  have he : Separates L := fun _ _ h => h ()
  apply analytic_probes he ho hy
  · intro a h
    exact ((time_smooth (hs t ht' a h) j).continuousAt.comp
      (f := fun b => (t,b)) (by fun_prop)).continuousWithinAt
  · intro b i z hz _
    let c := fun w : ℂ => b + w • direction i
    have hc : ContDiff ℂ ∞ c := by unfold c; fun_prop
    have hr := hc.restrict_scalars ℝ
    exact time_cr (g := fun p => F (p.1,c p.2)) ht.uniqueDiffOn ht'
      (fun u h => (hs u h _ hz).comp _ (f := fun p : ℝ × ℂ => (p.1,c p.2))
        (contDiffAt_fst.prodMk (hr.contDiffAt.comp _ contDiffAt_snd)))
      (fun u h => (ha u h _ hz).comp z (f := c) (hc.differentiable (by simp) z)) j


end Corner.Holo
