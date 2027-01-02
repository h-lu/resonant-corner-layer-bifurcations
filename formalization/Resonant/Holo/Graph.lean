module
public import Resonant.Holo.Uniform
@[expose] public noncomputable section
namespace Corner.Holo
open Set Filter Topology Metric
open scoped Classical ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k N l : ℕ} {D : Set X} {S : Set (ComplexAmp k)} {g : X × ComplexAmp k → ℂ}
    {x : X} {y : ComplexAmp k} {t r : ℝ} {T : Set ℝ}

lemma analytic_jets {d : Data N} [CompactSpace ↥d.closed] (hu : UniqueDiffOn ℝ d.closed)
    {F : ComplexGraph N k} (ht : IsOpen T) (ht' : t ∈ T)
    (hs : ∀ u ∈ T, ∀ y, ‖y‖ < r →
      ContDiffAt ℝ ∞ (Function.uncurry F.G) (u,y) ∧ DifferentiableAt ℂ (F.G u) y ∧
      ∀ x ∈ d.closed,
        ContDiffAt ℝ ∞ (fun p : (ℝ × ComplexAmp k) × E N => F.z p.1.1 p.1.2 p.2) ((u,y),x) ∧
        DifferentiableAt ℂ (fun a => F.z u a x) y) :
    AnalyticJets d F t r := by
  intro j l
  let S := ball (0:ComplexAmp k) r
  have hid (u : ℝ) (h : u ∈ T) (y : ComplexAmp k) (hy : y ∈ S) := hs u h y (mem_ball_zero_iff.mp hy)
  let g := fun p : E N × ComplexAmp k => iteratedDeriv j (fun u => F.z u p.2 p.1) t
  have hg : ∀ x ∈ d.closed, ∀ y ∈ S, ContDiffAt ℝ ∞ g (x,y) := by
    intro x hx y hy
    let Q := fun p : ℝ × (E N × ComplexAmp k) => F.z p.1 p.2.2 p.2.1
    have hq : ContDiffAt ℝ ∞ Q (t,(x,y)) :=
      ((hid t ht' y hy).2.2 x hx).1.comp (t,(x,y))
        (f := fun p : ℝ × (E N × ComplexAmp k) => ((p.1,p.2.2),p.2.1)) (by fun_prop)
    exact (time_smooth hq j).comp (x,y) (f := fun p => (t,p)) (by fun_prop)
  have ha : ∀ x ∈ d.closed, ∀ y ∈ S, DifferentiableAt ℂ (fun a => g (x,a)) y := by
    intro x hx y hy
    exact (temporal (F := fun p => F.z p.1 p.2 x) ht ht' isOpen_ball
      (fun u h a h' => ((hid u h a h').2.2 x hx).1.comp (u,a)
        (f := fun p => (p,x)) (by fun_prop))
      (fun u h a h' => ((hid u h a h').2.2 x hx).2) j hy).differentiableAt
  obtain ⟨J,hJ⟩ := spatial hu isOpen_ball hg ha l
  refine ⟨J,fun y hy => ?_⟩
  have hy' : y ∈ S := mem_ball_zero_iff.mpr hy
  exact ⟨(hJ _ hy').1, temporal (F := Function.uncurry F.G) ht ht' isOpen_ball
    (fun u h a h' => (hid u h a h').1)
    (fun u h a h' => (hid u h a h').2.1) j hy', (hJ _ hy').2⟩


end Corner.Holo
