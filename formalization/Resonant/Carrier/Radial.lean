module
public import Resonant.Band.Uniform
public import Resonant.NormalODE.Direct

@[expose] public noncomputable section
namespace Corner.Carrier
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
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


open NormalODE

structure Radial (F : Line) : Prop where
  reg : ContDiff ℝ ∞ F
  rapid : rapidWave (axial F)

lemma radial_of_schwartz {P : ℝ → Line} (hp : Schwartz univ P) : Radial (P 0) := by
  have hs := (hp 0).reg.slice (mem_univ (0:ℝ))
  have hd := Complex.ofRealCLM.contDiff.comp hs
  refine ⟨hs,hd.comp contDiff_fst,fun _ _ => rfl,fun i j => ?_⟩
  suffices Meridian.Bounds (axial (P 0)) j from this i
  apply Meridian.projection (ContinuousLinearMap.fst ℝ ℝ ℝ) hd
  intro m
  have hh : NormalODE.Bound univ (-(j:ℤ)) (rd P m) := by
    simpa using ((hp (-(j:ℤ)+m)).line m).bound
  obtain ⟨C,hC,hb⟩ := hh.weight (singleton_subset_iff.mpr (mem_univ (0:ℝ))) isCompact_singleton
  refine ⟨C,hC,fun z _ => ?_⟩
  change _ * ‖iteratedFDeriv ℝ m (Complex.ofRealLI ∘ P 0) z‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp),
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  have ha := hb 0 rfl z
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,le_div_iff₀' (by positivity)] at ha
  exact ha

def forcingLine (v : Normal) : Line := fun z => v.φ z ^ 2

lemma line_source (hv : Calibrated v) : Schwartz (univ : Set ℝ) (fun _ => forcingLine v) := by
  have hp : Schwartz (univ : Set ℝ) (fun _ => v.φ) :=
    fun m _ hσ => tail_symbol _ hv.smooth hσ hv.tail (Eventually.of_forall fun _ => rfl) m
  intro m
  have he := (hp m).mul (hp 0) isOpen_univ
  rw [add_zero] at he
  unfold forcingLine
  simpa only [pow_two,Pi.mul_def] using he

lemma regular (hv : Calibrated v) (ht : 0 ≤ t) (hne : t ≠ 1)
    (hu : ShiftedSolve v.lower (forcingLine v) U (t*v.a)) : Radial U := by
  have hp := line_source hv
  obtain ⟨P,hP,hs⟩ := direct hv.lower isOpen_univ
    (p := fun _ : ℝ => t*v.a) (fun _ _ => contDiffAt_const)
    (fun _ _ => hv.no_level ht hne) (hp (-1)).bound
  rw [(hP 0 trivial).2 U hu]
  exact radial_of_schwartz (schwartz_gain hp hs)

lemma source_rapid (hv : Calibrated v) : Radial (forcingLine v) :=
  radial_of_schwartz (line_source hv)


end Corner.Carrier
