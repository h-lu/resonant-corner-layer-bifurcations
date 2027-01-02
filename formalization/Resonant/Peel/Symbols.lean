module
public import Resonant.Peel.Potential

@[expose] public noncomputable section
namespace Corner.Peel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Shear Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point} {A : ℕ → Strip.Field} {l : ℤ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}
open Envelope
variable {Y : Coeff 2}


open Physical Outside

lemma potential_data (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) :
    ∃ U Y, Summed v M d₁ d₁.surface U (fun x _ => M.γ x) ∧
      Corner.Expansion v d₁ d₁.surface U Y ∧ ∀ n, Symbol (profile M Y n) := by
  have hall : Label d₁ d₁.surface := ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩
  obtain ⟨T,W,U,hw,hf⟩ := RefBuild.preliminary_exists hd hv hall
  have hu : Reference v d₁ d₁.surface U :=
    ⟨hf.smooth,hf.flat,hf.weights hd hw,⟨RefBuild.central T W,hf.expansion hd hall hw⟩,
      hf.composite hd hv hall hw⟩
  refine ⟨_,_,hm.2.2.2.2.2 _ hall hD.1 U hu,hf.expansion hd hall hw,fun n => ?_⟩
  have H := Strip.frame hm.1
  have hp : NormalODE.Both univ (n+1) (RefBuild.central T W n ∘ M.γ) := by
    intro σ hσ
    apply RefBuild.pull_symbol ((hw.centered hd n) σ hσ) isOpen_univ
    · exact fun _ _ => H.ga.contDiffAt
    intro x _
    have hx : M.γ x ∈ D := hm.2.2.2.1 ▸ mem_range_self x
    exact (T.near hd (hD.1 hx)).self_of_nhds
  have ha : NormalODE.Positive univ M.a := ⟨fun _ _ => H.sm.contDiffAt,fun _ _ => H.pos _⟩
  have ha' := hp.dilate isOpen_univ ha
  refine ⟨n+1,ha'.by_coeff (p := fun _ => 2) (fun _ _ => contDiffAt_const) isOpen_univ,?_⟩
  intro x
  funext z
  simp only [flip,profile,H.per x,H.gp x]

lemma source (hD : Label d₁ D) (hm : PlaneModel v d₁ D M)
    (hs : Summed v M d₁ d₁.surface U (fun x _ => M.γ x))
    (hy : Corner.Expansion v d₁ d₁.surface U Y) (ha : ∀ n, Symbol (profile M Y n)) :
    Source (fun q => Strip.pot M q.h q.p) (profile M Y) := by
  refine ⟨ha,fun n => ?_⟩
  cases n with
  | succ n => exact approx hD hm hs hy n
  | zero =>
    obtain ⟨e,he,h⟩ := approx hD hm hs hy 0
    exact ⟨_,(ha 0).poly.add (Shear.Poly.time.mul he),by simpa [sample] using h⟩


end Corner.Peel
