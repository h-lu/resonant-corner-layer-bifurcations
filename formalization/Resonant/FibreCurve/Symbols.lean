module
public import Resonant.FibreCurve.Trace
public import Resonant.Envelope.Model

@[expose] public noncomputable section
namespace Corner.FibreCurve
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Strip Band Shear Asymptotics
variable {N : ℕ} {d : Data N} {D : Set (Corner.E N)} {U : Family N} {Y : Coeff N}
  {v : Normal} {M : Cylinder} {P : ℝ → Corner.E N} {G : Strip.Field}
  {z t h x : ℝ} {p : Plane} {q : Point} {k j i n m : ℕ}

namespace Trace
variable (H : Trace v d D U Y M P G)
include H


open Physical Outside

lemma symbol (n : ℕ) :
    NormalODE.Both univ (n+1) (fun x z => Y n (P x) (M.a x*z)) := by
  obtain ⟨T,W,V,hw,hf⟩ := RefBuild.preliminary_exists H.geo H.cal H.lab
  have he := hf.expansion H.geo H.lab hw
  have hv : Reference v d D V :=
    ⟨hf.smooth,hf.flat,hf.weights H.geo hw,⟨_,he⟩,hf.composite H.geo H.cal H.lab hw⟩
  have hu := (Shared.same H.geo H.lab H.lab H.lab Subset.rfl Subset.rfl H.ref hv).coefficients
    H.cal H.expansion he
  have hp : NormalODE.Both univ (n+1) (RefBuild.central T W n ∘ P) := by
    intro σ hσ
    apply RefBuild.pull_symbol ((hw.centered H.geo n) σ hσ) isOpen_univ
    · exact fun _ _ => H.path.contDiffAt
    intro x _
    exact (T.near H.geo (H.surf x)).self_of_nhds
  have ha : NormalODE.Positive univ M.a := ⟨fun _ _ => H.frame.sm.contDiffAt,fun _ _ => H.frame.pos _⟩
  rw [show (fun x z => Y n (P x) (M.a x*z)) =
    NormalODE.stretch (RefBuild.central T W n ∘ P) M.a by
      funext x z; rw [hu n _ (H.mem x)]; rfl]
  exact hp.dilate isOpen_univ ha

lemma first_symbol : Envelope.Symbolic 2 (fun x z => M.first z x) := by
  refine ⟨?_,fun x => funext fun z => H.model.2.2.2.2.2.2.2.1 z x⟩
  simp_rw [H.first]
  exact H.symbol 1

lemma symbol_profile (n : ℕ) : Peel.Symbol (profile M Y P n) := by
  refine ⟨n+1,(H.symbol n).by_coeff (p := fun _ => 2)
    (fun _ _ => contDiffAt_const) isOpen_univ,?_⟩
  intro x
  funext z
  simp only [Peel.flip,profile,H.frame.per x,H.per x]

end Trace

end Corner.FibreCurve
