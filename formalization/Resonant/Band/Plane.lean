module
public import Resonant.Band.Reference
public import Resonant.Reference.Result

@[expose] public noncomputable section
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


variable {d : Data 2} {D : Set (Corner.E 2)} {U : Family 2}

lemma model_diff (hs : Summed v M d d.surface U (fun x _ => M.γ x)) :
    (fun q => pot M q.h q.p - actual M d U q) =O[limit] T := by
  obtain ⟨C,hC,hb⟩ := hs.2 0 0 1 one_pos
  refine IsBigO.trans ?_ (he.trans et)
  apply IsBigO.of_bound C
  filter_upwards [tend.eventually hb,pos] with q hq hp
  have ht := hq _ q.inside q.p.2 0
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp]
  simpa only [logD,norm_iteratedFDeriv_zero,iteratedDeriv_zero,Real.exp_zero,mul_one,one_mul,
    Real.norm_eq_abs,Real.rpow_one,pot,actual,stretch,mul_assoc] using ht

theorem plane (hv : Calibrated v) (hd : Geometry d) (hs : Label d D)
    (hm : PlaneModel v d D M) : Tube v M := by
  have hall : Label d d.surface := ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩
  obtain ⟨U,hu⟩ := RefBuild.single_reference hv hd hall
  have ht := hm.2.2.2.2.2 _ hall hs.1 U hu
  apply tube_of_diff (frame hm.1)
  exact ((model_diff ht).add (reference_diff hd hs hm hu)).congr_left (fun q => by ring)


end Corner.Band
