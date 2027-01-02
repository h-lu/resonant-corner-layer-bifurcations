module
public import Resonant.OuterPath.Series
public import Resonant.Gauge.Positive

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ}  {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}


abbrev Piece (N : ℕ) := Site N → Set (E N) → Family N
abbrev Box (N : ℕ) := ℝ × ℝ × E N

structure Probe (M : Setup N) where
  spot : Spot M.P
  D : Set (E N)
  label : Label spot.c.base.d D
  h : ℝ
  pos : 0 < h
  small : h ≤ 1

namespace Probe
variable (p : Probe M)
abbrev c := p.spot.c
abbrev d := p.c.base.d
abbrev x := p.spot.x
abbrev t := p.spot.t
abbrev a := p.spot.site
def loc : Box N := (p.h,p.spot.point)
def read (f : Piece N) (z : Box N) := f (p.c.run z.2.1) p.D z.1 z.2.2
def motion (L : ℝ) (z : Box N) := (p.t+z.2.1,p.x+p.h^L • z.2.2)
def move (L : ℝ) (z : Box N) : Box N := (p.h*Real.exp z.1,p.motion L z)
def back (L : ℝ) (z : Box N) : Box N :=
  (Real.log (z.1/p.h),z.2.1-p.t,(p.h^L)⁻¹ • (z.2.2-p.x))
def view (L : ℝ) (f : Piece N) := p.read f ∘ p.move L

lemma pow (A : ℝ) : 0 < p.h^A := Real.rpow_pos_of_pos p.pos _
lemma shrink (hA : 0 ≤ A) : p.h^A ≤ 1 := Real.rpow_le_one p.pos.le p.small hA
lemma anti (hab : B ≤ A) : p.h^A ≤ p.h^B :=
  Real.rpow_le_rpow_of_exponent_ge p.pos p.small hab

@[simp] lemma motion_zero (L : ℝ) : p.motion L 0 = p.spot.point := by
  simp [motion,Spot.point,t,x]
@[simp] lemma move_zero (L : ℝ) : p.move L 0 = p.loc := by simp [move,loc]
@[simp] lemma back_loc (L : ℝ) : p.back L p.loc = 0 := by
  simp [back,loc,Spot.point,div_self p.pos.ne',x,t]
@[simp] lemma view_zero (L : ℝ) (f : Piece N) : p.view L f 0 = f p.a p.D p.h p.x := by
  rw [view,Function.comp_apply,move_zero]
  rfl

lemma move_reg (L : ℝ) : ContDiff ℝ ∞ (p.move L) := by
  unfold move motion
  fun_prop
lemma back_reg (L : ℝ) : ContDiffAt ℝ ∞ (p.back L) p.loc := by
  have h : p.loc.1/p.h ≠ 0 := (div_pos p.pos p.pos).ne'
  unfold back
  fun_prop

lemma inverse (L : ℝ) {z : Box N} (hz : 0 < z.1) : p.move L (p.back L z) = z := by
  simp [move,motion,back,Real.exp_log (div_pos hz p.pos),mul_div_cancel₀ _ p.pos.ne',
    smul_inv_smul₀ (p.pow L).ne']

lemma unscale {f : Piece N} (h : ContDiffAt ℝ ∞ (p.view L f) 0) :
    ContDiffAt ℝ ∞ (p.read f) p.loc := by
  rw [← p.back_loc L] at h
  refine (h.comp p.loc (p.back_reg L)).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst p.loc).eventually
    (Ioi_mem_nhds p.pos)] with z hz
  simp [view,p.inverse L hz]

end Probe

variable {b : ι → Probe M} {f g : Piece N}
def Cost (b : ι → Probe M) (L A : ℝ) (f : Piece N) :=
  Weighted (fun i => (b i).h^A) (fun _ => (0:Box N)) (fun i => (b i).view L f)

def Same (b : ι → Probe M) (f g : Piece N) :=
  ∀ i, (b i).read f =ᶠ[𝓝 (b i).loc] (b i).read g

lemma Same.scaled (h : Same b f g) (L : ℝ) (i : ι) :
    (b i).view L f =ᶠ[𝓝 0] (b i).view L g :=
  (h i).comp_tendsto (by simpa [ContinuousAt] using (((b i).move_reg L).continuous.continuousAt (x := 0)))


end Corner.Lens
